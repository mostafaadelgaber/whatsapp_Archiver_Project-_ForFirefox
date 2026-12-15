"""
WhatsApp Archiver v2 - Desktop GUI edition (Firefox)

Install once:
    pip install selenium customtkinter pystray pillow

What's new in v2
  * Archives Images, PDF, Excel (.xlsx/.xls/.csv), Word (.docx/.doc) and Videos.
  * Archive-by-reply: reply to any old message with "أرشيف" (or "archive") and the
    script jumps to the quoted message, archives its file, then confirms.
  * Inventory + persistent history (archived_history.json): nothing is downloaded twice.
  * Retry every 15 s, 3 attempts, then wait 50 s, reload WhatsApp and reopen the same chat.
  * Weekly log files in ./Weekly_Logs (one file per ISO week).
  * One JS call per scan cycle (low CPU), bounded in-memory sets (low RAM).
  * Human-like random delays, burst cool-downs and reply rate limiting.

The "تم الارشفة" confirmation is only sent after the file is verified on disk.
"""
import selenium.webdriver.firefox.webdriver
import selenium.webdriver.firefox.service
import selenium.webdriver.firefox.options
import json
import queue
import subprocess
import sys
import threading
import tkinter as tk
from collections import OrderedDict
from datetime import datetime, timedelta
from tkinter import filedialog, ttk

import customtkinter as ctk
import pystray
from PIL import Image, ImageDraw, ImageTk

# =====================================================================
# CORE AUTOMATION CODE
# =====================================================================
import base64
import gc
import os
import random
import re
import time
from selenium import webdriver
from selenium.webdriver.common.action_chains import ActionChains
from selenium.webdriver.common.by import By
from selenium.webdriver.common.keys import Keys
from selenium.webdriver.firefox.options import Options

# ---------------------------------------------------------------------
# Tunable constants (all timings live here)
# ---------------------------------------------------------------------
RETRY_INTERVAL = 15          # seconds between download retries of the same file
MAX_ATTEMPTS = 3             # consecutive attempts per file before giving up
RELOAD_WAIT = 50             # seconds to wait before reloading the page after failures
MAX_REPLY_ATTEMPTS = 3       # confirmation-reply attempts before reload
REPLY_RETRY_INTERVAL = 8     # seconds between reply attempts
MIN_REPLY_GAP = 8            # minimum seconds between two confirmation replies
BURST_SIZE = 8               # items processed before a long cool-down
BURST_COOLDOWN = (45, 90)    # seconds, random range
ITEM_GAP = (4, 9)            # seconds, random pause between two archived items
FAIL_STREAK_COOLDOWN = 300   # seconds of rest after 5 consecutive failed files
POLL_BASE = 3.0              # base scan interval (seconds); grows up to POLL_MAX when idle
POLL_MAX = 7.0

DONE_TEXT = "تم الارشفة"                 # confirmation text sent as a quoted reply
TRIGGER_WORDS = ("ارشيف", "archive")     # compared after Arabic normalisation

# 1. Folders & persistent Firefox profile setup (anchored to the script folder so the
#    same profile/session is always reused, no matter where the script is launched from)
APP_DIR = os.path.dirname(os.path.abspath(__file__))
BASE_DIR = APP_DIR
DOWNLOAD_FOLDER = os.path.join(BASE_DIR, "WhatsApp_Archive")
PROFILE_FOLDER = os.path.join(BASE_DIR, "Firefox_WhatsApp_Profile")
LOG_FOLDER = os.path.join(BASE_DIR, "Weekly_Logs")
HISTORY_PATH = os.path.join(BASE_DIR, "archived_history.json")

os.makedirs(DOWNLOAD_FOLDER, exist_ok=True)
os.makedirs(PROFILE_FOLDER, exist_ok=True)
os.makedirs(LOG_FOLDER, exist_ok=True)

ARCHIVE_BACKLOG = True       # GUI option: archive unarchived files already loaded at start

# 2. Configure Official Firefox with saved session & direct downloads
options = Options()
options.add_argument("-profile")
options.add_argument(PROFILE_FOLDER)

options.set_preference("browser.download.folderList", 2)
options.set_preference("browser.download.dir", DOWNLOAD_FOLDER)
options.set_preference("browser.download.useDownloadDir", True)
options.set_preference(
    "browser.helperApps.neverAsk.saveToDisk",
    "application/pdf,image/jpeg,image/png,image/webp,application/octet-stream,"
    "application/vnd.openxmlformats-officedocument.spreadsheetml.sheet,application/vnd.ms-excel,text/csv,"
    "application/vnd.openxmlformats-officedocument.wordprocessingml.document,application/msword,"
    "video/mp4,video/quicktime,video/x-msvideo,video/x-matroska,video/webm,video/3gpp",
)
options.set_preference("pdfjs.disabled", True)
# Extra safety-net prefs: never prompt, never open PDFs inline, never pop the download panel
options.set_preference("browser.download.always_ask_before_handling_new_types", False)
options.set_preference("browser.download.open_pdf_attachments_inline", False)
options.set_preference("browser.download.manager.showWhenStarting", False)
options.set_preference("browser.download.alwaysOpenPanel", False)
options.set_preference("browser.helperApps.alwaysAsk.force", False)
# Reduce obvious automation markers (best effort; cannot be fully hidden)
options.set_preference("dom.webdriver.enabled", False)
options.set_preference("privacy.resistFingerprinting", False)


# ---------------------------------------------------------------------
# Small utilities: human-like timing, Arabic normalisation, bounded set
# ---------------------------------------------------------------------
def jitter(base, low=0.85, high=1.5):
    """Randomise a base delay so actions never follow a fixed rhythm."""
    return base * random.uniform(low, high)


def human_pause(lo, hi):
    time.sleep(random.uniform(lo, hi))


_AR_MARKS = re.compile(r"[\u064B-\u065F\u0670\u0640]")


def normalize_ar(text):
    """Lower-case, strip diacritics/tatweel and unify alef/yaa/taa-marbuta variants."""
    t = _AR_MARKS.sub("", (text or "").lower())
    for ch in "أإآٱ":
        t = t.replace(ch, "ا")
    return t.replace("ى", "ي").replace("ة", "ه")


DONE_NORM = normalize_ar(DONE_TEXT)


class BoundedSet:
    """Set that forgets its oldest entries past `maxlen` (keeps RAM flat in long runs)."""

    def __init__(self, maxlen=20000):
        self._d = OrderedDict()
        self._max = maxlen

    def add(self, item):
        if item in self._d:
            self._d.move_to_end(item)
            return
        self._d[item] = None
        if len(self._d) > self._max:
            self._d.popitem(last=False)

    def __contains__(self, item):
        return item in self._d

    def __len__(self):
        return len(self._d)


# ---------------------------------------------------------------------
# Weekly log (one file per ISO week, created automatically)
# ---------------------------------------------------------------------
class WeeklyLog:
    LABELS = {
        "ARCHIVED": "ARCHIVED (مؤرشف)",
        "FAILED": "FAILED (فشل)",
        "PENDING": "PENDING REVIEW (بانتظار المراجعة)",
        "SKIPPED": "SKIPPED (مؤرشف مسبقًا)",
        "RETRY": "RETRY (إعادة محاولة)",
        "RELOAD": "PAGE RELOAD (إعادة تحميل الصفحة)",
        "INFO": "INFO",
    }

    def __init__(self, folder):
        self.folder = folder
        self._lock = threading.Lock()

    def _path(self, now):
        iso = now.isocalendar()
        return os.path.join(self.folder, f"WhatsApp_Log_{iso[0]}-W{iso[1]:02d}.txt")

    def write(self, status, kind="", item="", detail=""):
        try:
            now = datetime.now()
            path = self._path(now)
            with self._lock:
                os.makedirs(self.folder, exist_ok=True)
                is_new = not os.path.exists(path)
                with open(path, "a", encoding="utf-8") as f:
                    if is_new:
                        monday = (now - timedelta(days=now.weekday())).date()
                        sunday = monday + timedelta(days=6)
                        iso = now.isocalendar()
                        f.write(f"=== WhatsApp Archiver weekly log | week {iso[1]} of {iso[0]} | {monday} -> {sunday} ===\n")
                    label = self.LABELS.get(status, status)
                    parts = [now.strftime("%Y-%m-%d %H:%M:%S"), label, kind or "-", (item or "-")[:40], detail or ""]
                    f.write(" | ".join(parts).rstrip(" |") + "\n")
        except Exception as e:
            print(f"[LOG][WARN] Could not write weekly log: {e}")


WLOG = WeeklyLog(LOG_FOLDER)


# ---------------------------------------------------------------------
# Persistent archive history (archived_history.json)
# ---------------------------------------------------------------------
class ArchiveHistory:
    def __init__(self, path):
        self.path = path
        self._lock = threading.Lock()
        self.data = {"items": {}, "requests": {}}
        self._load()

    def _load(self):
        try:
            with open(self.path, "r", encoding="utf-8") as f:
                data = json.load(f)
            if not isinstance(data, dict) or not isinstance(data.get("items"), dict):
                raise ValueError("unexpected structure")
            data.setdefault("requests", {})
            self.data = data
        except FileNotFoundError:
            pass
        except Exception as e:
            try:
                os.replace(self.path, self.path + ".corrupt")
            except Exception:
                pass
            self.data = {"items": {}, "requests": {}}
            print(f"[HISTORY][WARN] History file was unreadable ({e}); started a fresh one.")

    def _save(self):
        tmp = self.path + ".tmp"
        try:
            with open(tmp, "w", encoding="utf-8") as f:
                json.dump(self.data, f, ensure_ascii=False, indent=1)
            os.replace(tmp, self.path)
        except Exception as e:
            print(f"[HISTORY][WARN] Could not save history: {e}")

    def status(self, rid):
        return self.data["items"].get(rid, {}).get("status")

    def is_archived(self, rid):
        return self.status(rid) == "archived"

    def is_replied(self, rid):
        return bool(self.data["items"].get(rid, {}).get("replied"))

    def files_exist(self, rid):
        for p in self.data["items"].get(rid, {}).get("files", []):
            try:
                if os.path.isfile(p) and os.path.getsize(p) > 0:
                    return True
            except Exception:
                pass
        return False

    def record(self, rid, status, kind, files=None, attempts=0):
        with self._lock:
            item = self.data["items"].setdefault(rid, {})
            item.update({
                "status": status,
                "kind": kind,
                "attempts": attempts,
                "updated": datetime.now().isoformat(timespec="seconds"),
            })
            if files:
                item["files"] = [os.path.join(DOWNLOAD_FOLDER, f) for f in files]
            self._save()

    def mark_replied(self, rid):
        with self._lock:
            item = self.data["items"].setdefault(rid, {})
            item["replied"] = True
            self._save()

    def request_done(self, rid):
        return rid in self.data["requests"]

    def mark_request(self, rid, outcome):
        with self._lock:
            self.data["requests"][rid] = {
                "outcome": outcome,
                "time": datetime.now().isoformat(timespec="seconds"),
            }
            self._save()


HISTORY = ArchiveHistory(HISTORY_PATH)


class BotState:
    """In-memory working sets for one run (all bounded)."""

    def __init__(self, backlog):
        self.seen = BoundedSet(30000)         # every row id ever observed
        self.processed = BoundedSet(30000)    # rows already handled this session
        self.fresh = BoundedSet(8000)         # rows that appeared after start (real new messages)
        self.srcs = BoundedSet(4000)          # blob URLs of images already saved
        self.skip_logged = BoundedSet(4000)
        self.backlog = backlog
        self.fail_streak = 0
        self.burst = 0
        self.last_work = time.time()

    def mark(self, ids):
        for i in ids:
            self.processed.add(i)

    def add_srcs(self, srcs):
        for s in srcs:
            self.srcs.add(s)


CURRENT_CHAT = {"title": ""}
_last_reply = {"t": 0.0}


# ---------------------------------------------------------------------
# Row helpers
# ---------------------------------------------------------------------
def get_row_ids(row):
    """Get all data-id attributes inside a row (albums can contain multiple data-ids)."""
    ids = []
    try:
        for el in row.find_elements(By.CSS_SELECTOR, "[data-id]"):
            did = el.get_attribute("data-id")
            if did and did not in ids:
                ids.append(did)
    except Exception:
        pass
    return ids


def find_row_by_id(driver, target_id):
    """Re-locate row dynamically to prevent StaleElementReferenceException."""
    try:
        el = driver.find_element(By.CSS_SELECTOR, f"[data-id='{target_id}']")
        return el.find_element(By.XPATH, "./ancestor::div[@role='row']")
    except Exception:
        return None


def get_media_images_in_row(row):
    """Return all actual media blob images in a row (excluding tiny profile avatars)."""
    media_imgs = []
    seen_srcs = set()
    try:
        for img in row.find_elements(By.CSS_SELECTOR, "img[src^='blob:']"):
            try:
                size = img.size
                src = img.get_attribute("src")
                if size.get("width", 0) >= 70 and size.get("height", 0) >= 70:
                    if src and src not in seen_srcs:
                        seen_srcs.add(src)
                        media_imgs.append(img)
            except Exception:
                pass
    except Exception:
        pass
    return media_imgs


def get_album_plus_count(row):
    """Detect '+N' badge on an album tile if more than 4 images exist."""
    try:
        txt = row.text or ""
        matches = re.findall(r"\+\s*(\d+)", txt)
        if matches:
            return max(int(m) for m in matches)
    except Exception:
        pass
    return 0


# One JavaScript call returns a compact summary of every loaded row. This replaces
# hundreds of individual WebDriver round-trips per cycle (the main CPU saver).
SCAN_ROWS_JS = r"""
var QSEL = "[data-testid='quoted-message'], [aria-label*='Quoted' i], [aria-label*='مقتبس'], [aria-label*='اقتباس']";
var VSEL = "video, [data-icon*='video'], [aria-label*='video' i], [aria-label*='فيديو']";
var out = [];
var rows = document.querySelectorAll("div[role='row']");
for (var i = 0; i < rows.length; i++) {
  var row = rows[i];
  var ids = [];
  var els = row.querySelectorAll('[data-id]');
  for (var j = 0; j < els.length; j++) {
    var d = els[j].getAttribute('data-id');
    if (d && ids.indexOf(d) < 0) { ids.push(d); }
  }
  if (!ids.length) { continue; }
  var q = null;
  try { q = row.querySelector(QSEL); } catch (e) { q = null; }
  var own = '';
  if (q) {
    var c = row.cloneNode(true);
    var qc = null;
    try { qc = c.querySelector(QSEL); } catch (e2) { qc = null; }
    if (qc && qc.parentNode) { qc.parentNode.removeChild(qc); }
    own = c.textContent || '';
  } else {
    own = row.innerText || '';
  }
  var video = false;
  var vs = [];
  try { vs = row.querySelectorAll(VSEL); } catch (e3) { vs = []; }
  for (var k = 0; k < vs.length; k++) {
    if (!(q && q.contains(vs[k]))) { video = true; break; }
  }
  var imgs = [];
  var il = row.querySelectorAll("img[src^='blob:']");
  for (var m = 0; m < il.length; m++) {
    if (q && q.contains(il[m])) { continue; }
    var r = il[m].getBoundingClientRect();
    if (r.width >= 70 && r.height >= 70) { imgs.push(il[m].src); }
  }
  out.push({ids: ids, own: own.slice(0, 2000), quoted: !!q, imgs: imgs, video: video});
}
return out;
"""

DOC_EXT_RE = re.compile(r"\.(pdf|xlsx|xls|csv|docx|doc)\b", re.I)
VIDEO_EXT_RE = re.compile(r"\.(mp4|mov|avi|mkv|webm|3gp|m4v|wmv|flv)\b", re.I)
KIND_LABEL = {"image": "IMAGE(S)", "doc": "DOCUMENT", "video": "VIDEO"}


def scan_rows(driver):
    try:
        data = driver.execute_script(SCAN_ROWS_JS)
        return data if isinstance(data, list) else []
    except Exception as e:
        print(f"[WARN] Row scan failed: {e}")
        return []


def classify_row(info):
    """Return 'doc', 'video', 'image' or None. Quoted content is already excluded by the scan."""
    own = info.get("own", "")
    if DOC_EXT_RE.search(own):
        return "doc"
    if info.get("video") or VIDEO_EXT_RE.search(own):
        return "video"          # video wins over image: its thumbnail is also a blob image
    if info.get("imgs"):
        return "image"
    return None


# ---------------------------------------------------------------------
# Image handling
# ---------------------------------------------------------------------
def collect_album_images_via_lightbox(driver, row, saved_blob_srcs, base_ts):
    """
    Open the image lightbox on an album to capture all images including hidden ones behind '+N',
    then close the lightbox cleanly.
    """
    saved_files = []
    imgs = get_media_images_in_row(row)
    if not imgs:
        return saved_files

    try:
        driver.execute_script("arguments[0].scrollIntoView({block: 'center'});", imgs[0])
        time.sleep(jitter(0.3))
        imgs[0].click()
        time.sleep(jitter(1.0))

        visited_viewer_srcs = set()
        max_steps = 25  # Safety guard for large albums

        for step in range(1, max_steps + 1):
            viewer_imgs = driver.find_elements(
                By.CSS_SELECTOR,
                "div[data-animate-modal-popup='true'] img[src^='blob:'], "
                "div[role='dialog'] img[src^='blob:'], "
                "img[src^='blob:']",
            )

            best_img = None
            best_area = 0
            for vimg in viewer_imgs:
                try:
                    if not vimg.is_displayed():
                        continue
                    s = vimg.size
                    area = s.get("width", 0) * s.get("height", 0)
                    if area > best_area and s.get("width", 0) >= 150:
                        best_area = area
                        best_img = vimg
                except Exception:
                    pass

            if best_img:
                vsrc = best_img.get_attribute("src")
                if vsrc and vsrc not in visited_viewer_srcs:
                    visited_viewer_srcs.add(vsrc)
                    filename = f"{base_ts}_{len(saved_files) + 1}_image.jpg"
                    full_path = os.path.join(DOWNLOAD_FOLDER, filename)
                    if save_blob_image(driver, best_img, full_path) and os.path.getsize(full_path) > 0:
                        saved_files.append(filename)
                        saved_blob_srcs.add(vsrc)
                        print(f"[SAVED] (Album #{len(saved_files)}) Verified on disk: {filename}")

            # Try clicking Next arrow in lightbox or pressing ArrowRight
            next_btns = driver.find_elements(
                By.CSS_SELECTOR,
                "span[data-icon='chevron-right-alt'], span[data-icon='chevron-right'], "
                "button[aria-label*='Next'], button[aria-label*='التالي']",
            )
            clicked_next = False
            for nbtn in next_btns:
                try:
                    if nbtn.is_displayed():
                        nbtn.click()
                        clicked_next = True
                        break
                except Exception:
                    pass

            if not clicked_next:
                ActionChains(driver).send_keys(Keys.ARROW_RIGHT).perform()

            time.sleep(jitter(0.7))

            # Check if image changed; if we cycled or reached the end, stop
            after_imgs = driver.find_elements(By.CSS_SELECTOR, "img[src^='blob:']")
            after_srcs = set()
            for aimg in after_imgs:
                try:
                    if aimg.is_displayed() and aimg.size.get("width", 0) >= 150:
                        asrc = aimg.get_attribute("src")
                        if asrc:
                            after_srcs.add(asrc)
                except Exception:
                    pass

            if after_srcs and after_srcs.issubset(visited_viewer_srcs) and step > 1:
                break

    except Exception as e:
        print(f"[WARN] Lightbox album capture issue: {e}")
    finally:
        try:
            ActionChains(driver).send_keys(Keys.ESCAPE).perform()
            time.sleep(jitter(0.5))
        except Exception:
            pass

    return saved_files


def save_blob_image(driver, img_element, save_path):
    """Extract image directly from browser memory."""
    try:
        src = img_element.get_attribute("src")
        if not src or not src.startswith("blob:"):
            return False

        b64_data = driver.execute_async_script(
            """
            var url = arguments[0];
            var callback = arguments[1];
            fetch(url).then(res => res.blob()).then(blob => {
                var reader = new FileReader();
                reader.onloadend = () => callback(reader.result.split(',')[1]);
                reader.readAsDataURL(blob);
            }).catch(() => callback(null));
            """,
            src,
        )
        if b64_data:
            with open(save_path, "wb") as f:
                f.write(base64.b64decode(b64_data))
            return True
    except Exception as e:
        print(f"[ERROR] Image save failed: {e}")
    return False


def archive_images(driver, rid, saved_blob_srcs, skip_saved=True):
    """Save a single image or a whole album. Returns the list of verified file names."""
    saved_files = []
    fresh_row = find_row_by_id(driver, rid)
    if not fresh_row:
        return saved_files

    imgs = get_media_images_in_row(fresh_row)
    plus_count = get_album_plus_count(fresh_row)
    base_ts = int(time.time())

    if len(imgs) > 1 or plus_count > 0:
        print(f"[INFO] Album detected ({len(imgs)} visible tiles, +{plus_count} extra). Capturing full album...")
        saved_files = collect_album_images_via_lightbox(driver, fresh_row, saved_blob_srcs, base_ts)

    # Single image (or album capture produced nothing): save the visible tiles directly.
    # If the lightbox already saved the full-size album, skip the tiles to avoid duplicates.
    if not saved_files:
        fresh_row = find_row_by_id(driver, rid)
        if fresh_row:
            for idx, img in enumerate(get_media_images_in_row(fresh_row), start=1):
                try:
                    src = img.get_attribute("src")
                    if not src or (skip_saved and src in saved_blob_srcs):
                        continue
                    filename = f"{base_ts}_{len(saved_files) + 1}_image.jpg"
                    full_path = os.path.join(DOWNLOAD_FOLDER, filename)
                    if save_blob_image(driver, img, full_path) and os.path.getsize(full_path) > 0:
                        saved_files.append(filename)
                        saved_blob_srcs.add(src)
                        print(f"[SAVED] Verified on disk: {filename}")
                    time.sleep(jitter(0.3))
                except Exception as img_err:
                    print(f"[ERROR] Failed saving image #{idx}: {img_err}")
    return saved_files


# ---------------------------------------------------------------------
# Chat title / reload / reopen
# ---------------------------------------------------------------------
def get_active_chat_title(driver):
    """Capture the title/name of the currently open chat so it can be reopened after refresh."""
    header_selectors = [
        "#main header span[dir='auto']",
        "#main header div[role='button'] span[title]",
        "header span[title]",
    ]
    for sel in header_selectors:
        try:
            els = driver.find_elements(By.CSS_SELECTOR, sel)
            for el in els:
                txt = (el.get_attribute("title") or el.text or "").strip()
                if txt and len(txt) < 120:
                    return txt
        except Exception:
            pass
    return ""


def remember_chat(driver):
    title = get_active_chat_title(driver)
    if title:
        CURRENT_CHAT["title"] = title
    return title


def reopen_chat_by_title(driver, chat_title, timeout=20):
    """Re-open the previously active chat after a page refresh."""
    if not chat_title:
        return False

    start = time.time()
    while time.time() - start < timeout:
        if driver.find_elements(By.CSS_SELECTOR, "footer div[contenteditable='true']"):
            current_title = get_active_chat_title(driver)
            if current_title == chat_title:
                return True
        time.sleep(1)

    try:
        candidates = driver.find_elements(
            By.XPATH,
            f"//div[@id='pane-side']//span[@title={repr(chat_title)}] | //div[@id='pane-side']//span[normalize-space()={repr(chat_title)}]",
        )
        for cand in candidates:
            try:
                if cand.is_displayed():
                    cand.click()
                    time.sleep(jitter(1.5))
                    return True
            except Exception:
                pass
    except Exception:
        pass

    try:
        search_boxes = driver.find_elements(
            By.CSS_SELECTOR,
            "div[contenteditable='true'][data-tab='3'], div[aria-label*='Search'], div[aria-label*='بحث']",
        )
        if search_boxes:
            box = search_boxes[0]
            box.click()
            time.sleep(jitter(0.3))
            driver.execute_script(
                """
                const el = arguments[0];
                const text = arguments[1];
                el.focus();
                document.execCommand('selectAll', false, null);
                document.execCommand('delete', false, null);
                document.execCommand('insertText', false, text);
                """,
                box,
                chat_title,
            )
            time.sleep(jitter(1.2))
            results = driver.find_elements(
                By.XPATH,
                f"//div[@id='pane-side']//span[@title={repr(chat_title)}] | //div[@id='pane-side']//span[normalize-space()={repr(chat_title)}]",
            )
            for res in results:
                try:
                    if res.is_displayed():
                        res.click()
                        time.sleep(jitter(1.5))
                        return True
                except Exception:
                    pass
    except Exception as e:
        print(f"[WARN] Could not reopen chat '{chat_title}': {e}")

    return False


def reload_and_restore_chat(driver, reason, wait=RELOAD_WAIT):
    """Wait `wait` seconds, reload WhatsApp, and reopen the chat that was open before."""
    chat = get_active_chat_title(driver) or CURRENT_CHAT["title"]
    print(f"[RELOAD] {reason}. Waiting {wait}s before reloading the page (chat: '{chat}')...")
    WLOG.write("RELOAD", "", "", f"{reason}; chat='{chat}'; waiting {wait}s before reload")
    time.sleep(wait + random.uniform(0, 2))

    try:
        driver.refresh()
    except Exception as e:
        print(f"[RELOAD][WARN] Refresh raised: {e}")
    try:  # a "Leave site?" prompt may appear
        driver.switch_to.alert.accept()
    except Exception:
        pass

    deadline = time.time() + 180
    ready = False
    while time.time() < deadline:
        try:
            if driver.find_elements(By.CSS_SELECTOR, "#pane-side, footer div[contenteditable='true']"):
                ready = True
                break
        except Exception:
            pass
        time.sleep(1)
    if not ready:
        print("[RELOAD][WARN] WhatsApp did not finish loading within 180s.")
        WLOG.write("RELOAD", "", "", "page did not finish loading in 180s")
        return False

    time.sleep(jitter(2.5))
    reopened = True
    if chat:
        reopened = reopen_chat_by_title(driver, chat)
        print(f"[RELOAD] Reopen chat '{chat}' status: {reopened}")
        time.sleep(jitter(2.0))
    WLOG.write("RELOAD", "", "", f"page reloaded; chat '{chat}' reopened={reopened}")
    return reopened


def scroll_to_bottom(driver):
    """Return to the newest messages after jumping to an old message."""
    try:
        for btn in driver.find_elements(
            By.CSS_SELECTOR,
            "span[data-icon='down'], [aria-label*='Scroll to bottom' i], button[aria-label*='أسفل']",
        ):
            try:
                if btn.is_displayed():
                    btn.click()
                    time.sleep(jitter(1.5))
                    break
            except Exception:
                pass
        driver.execute_script(
            "var r = document.querySelectorAll(\"div[role='row']\");"
            "if (r.length) { r[r.length - 1].scrollIntoView({block: 'end'}); }"
        )
        time.sleep(jitter(1.0))
    except Exception as e:
        print(f"[WARN] Could not scroll back to the newest messages: {e}")


# ---------------------------------------------------------------------
# Quoted reply (confirmation message)
# ---------------------------------------------------------------------
def is_reply_quote_open(driver, baseline_footer_height=None):
    """Check whether WhatsApp's quoted-reply banner is visible above the footer input."""
    quote_selectors = (
        "footer [data-testid='quoted-message'], "
        "footer [aria-label*='Cancel'], "
        "footer [aria-label*='إلغاء'], "
        "footer button[aria-label*='Close'], "
        "footer span[data-icon='x'], "
        "footer span[data-icon='close']"
    )
    if len(driver.find_elements(By.CSS_SELECTOR, quote_selectors)) > 0:
        return True

    if baseline_footer_height is not None:
        footers = driver.find_elements(By.CSS_SELECTOR, "footer")
        if footers:
            current_h = footers[-1].size.get("height", 0)
            if current_h > baseline_footer_height + 25:
                return True

    return False


def click_reply_from_open_menu(driver, baseline_footer_height):
    """Find and click the Reply option in any currently open context/dropdown menu."""
    time.sleep(jitter(0.5))
    reply_btns = driver.find_elements(
        By.XPATH,
        "//li[contains(., 'Reply') or contains(., 'رد')] | "
        "//div[@role='button'][contains(., 'Reply') or contains(., 'رد')] | "
        "//button[contains(., 'Reply') or contains(., 'رد')]",
    )
    for btn in reply_btns:
        try:
            if btn.is_displayed():
                btn.click()
                time.sleep(jitter(0.5))
                if is_reply_quote_open(driver, baseline_footer_height):
                    return True
        except Exception:
            pass
    return False


def open_quoted_reply(driver, target_id):
    """Open quoted reply on a specific message dynamically. Returns True only if quote banner opens."""
    row = find_row_by_id(driver, target_id)
    if not row:
        return False

    footers = driver.find_elements(By.CSS_SELECTOR, "footer")
    baseline_footer_height = footers[-1].size.get("height", 0) if footers else 0

    if is_reply_quote_open(driver, baseline_footer_height):
        return True

    bubbles = row.find_elements(By.CSS_SELECTOR, "div[data-id]")
    target = bubbles[0] if bubbles else row

    driver.execute_script("arguments[0].scrollIntoView({block: 'center'});", target)
    time.sleep(jitter(0.3))

    row = find_row_by_id(driver, target_id)
    if not row:
        return False

    # 1. Hover over message row to reveal hover icons / menu arrow
    ActionChains(driver).move_to_element(row).perform()
    time.sleep(jitter(0.6))

    row = find_row_by_id(driver, target_id)
    if not row:
        return False

    quick_reply_icons = row.find_elements(
        By.CSS_SELECTOR,
        "span[data-icon='reply'], button[aria-label*='Reply'], button[aria-label*='رد']",
    )
    for idx in range(len(quick_reply_icons)):
        try:
            fresh_row = find_row_by_id(driver, target_id)
            if not fresh_row:
                break
            icons = fresh_row.find_elements(
                By.CSS_SELECTOR,
                "span[data-icon='reply'], button[aria-label*='Reply'], button[aria-label*='رد']",
            )
            if idx < len(icons) and icons[idx].is_displayed():
                icons[idx].click()
                time.sleep(jitter(0.5))
                if is_reply_quote_open(driver, baseline_footer_height):
                    return True
        except Exception:
            pass

    row = find_row_by_id(driver, target_id)
    if not row:
        return False

    arrows = row.find_elements(
        By.CSS_SELECTOR,
        "span[data-icon='down-context'], span[data-icon='ic-chevron-down'], button[aria-label*='Menu'], button[aria-label*='القائمة']",
    )
    for idx in range(len(arrows)):
        try:
            fresh_row = find_row_by_id(driver, target_id)
            if not fresh_row:
                break
            fresh_arrows = fresh_row.find_elements(
                By.CSS_SELECTOR,
                "span[data-icon='down-context'], span[data-icon='ic-chevron-down'], button[aria-label*='Menu'], button[aria-label*='القائمة']",
            )
            if idx < len(fresh_arrows) and fresh_arrows[idx].is_displayed():
                fresh_arrows[idx].click()
                if click_reply_from_open_menu(driver, baseline_footer_height):
                    return True
                ActionChains(driver).send_keys(Keys.ESCAPE).perform()
                time.sleep(jitter(0.3))
        except Exception:
            pass

    # 2. Right-click on a fresh bubble element to open context menu -> Reply
    try:
        fresh_row = find_row_by_id(driver, target_id)
        if fresh_row:
            fresh_bubbles = fresh_row.find_elements(By.CSS_SELECTOR, "div[data-id]")
            fresh_target = fresh_bubbles[0] if fresh_bubbles else fresh_row
            ActionChains(driver).move_to_element(fresh_target).context_click(fresh_target).perform()
            if click_reply_from_open_menu(driver, baseline_footer_height):
                return True
            ActionChains(driver).send_keys(Keys.ESCAPE).perform()
            time.sleep(jitter(0.3))
    except Exception:
        pass

    return False


def _respect_reply_gap():
    """Never send two confirmation replies back-to-back."""
    wait = MIN_REPLY_GAP - (time.time() - _last_reply["t"])
    if wait > 0:
        time.sleep(wait + random.uniform(0.5, 2.5))


def send_reply_once(driver, target_id, reply_text=DONE_TEXT):
    """Single attempt to quote-reply directly to the specific message without duplicating text."""
    row = find_row_by_id(driver, target_id)
    if not row:
        print("[WARN] Could not relocate message for reply.")
        return False

    if not open_quoted_reply(driver, target_id):
        print("[WARN] Could not open quoted Reply box on target message.")
        return False

    input_boxes = driver.find_elements(By.CSS_SELECTOR, "footer div[contenteditable='true']")
    if not input_boxes:
        print("[ERROR] Message input box not found.")
        return False

    input_box = input_boxes[-1]
    input_box.click()
    time.sleep(jitter(0.3))

    clear_js = """
        const el = arguments[0];
        el.focus();
        document.execCommand('selectAll', false, null);
        document.execCommand('delete', false, null);
    """
    driver.execute_script(clear_js, input_box)

    # Type like a person (random per-character delay); fall back to instant insert
    typed_ok = False
    try:
        for ch in reply_text:
            input_box.send_keys(ch)
            time.sleep(random.uniform(0.05, 0.16))
        refetched = driver.find_elements(By.CSS_SELECTOR, "footer div[contenteditable='true']")
        if refetched:
            input_box = refetched[-1]
            typed_ok = bool((input_box.text or "").strip())
    except Exception:
        typed_ok = False

    if not typed_ok:
        driver.execute_script(
            """
            const el = arguments[0];
            const text = arguments[1];
            el.focus();
            document.execCommand('selectAll', false, null);
            document.execCommand('delete', false, null);
            document.execCommand('insertText', false, text);
            """,
            input_box,
            reply_text,
        )
    time.sleep(jitter(0.5))

    send_btns = driver.find_elements(
        By.CSS_SELECTOR,
        "footer button[aria-label*='Send'], footer button[aria-label*='إرسال'], footer span[data-icon='send']",
    )
    sent = False
    for btn in reversed(send_btns):
        try:
            if btn.is_displayed():
                btn.click()
                sent = True
                break
        except Exception:
            pass

    if not sent:
        input_boxes = driver.find_elements(By.CSS_SELECTOR, "footer div[contenteditable='true']")
        if input_boxes:
            input_boxes[-1].send_keys(Keys.ENTER)

    time.sleep(jitter(0.8))
    _last_reply["t"] = time.time()
    return True


def reply_with_retry_and_refresh(driver, target_id, reply_text=DONE_TEXT, max_attempts=MAX_REPLY_ATTEMPTS):
    """
    Retry sending the reply. After `max_attempts` failed attempts, wait, reload the page
    and reopen the active chat, then try once more.
    """
    _respect_reply_gap()
    for attempt in range(1, max_attempts + 1):
        try:
            if send_reply_once(driver, target_id, reply_text):
                return True
            print(f"[WARN] Reply attempt {attempt}/{max_attempts} failed.")
        except Exception as e:
            print(f"[ERROR] Reply attempt {attempt}/{max_attempts} exception: {e}")

        if attempt < max_attempts:
            print(f"[INFO] Waiting {REPLY_RETRY_INTERVAL} seconds before retrying reply...")
            time.sleep(jitter(REPLY_RETRY_INTERVAL, 1.0, 1.25))

    reload_and_restore_chat(driver, f"{max_attempts} reply attempts failed")

    try:
        if send_reply_once(driver, target_id, reply_text):
            return True
    except Exception as e:
        print(f"[ERROR] Post-reload reply exception: {e}")

    return False


def send_confirmation(driver, rid):
    """Send the quoted confirmation. Call ONLY after the file is verified on disk."""
    if reply_with_retry_and_refresh(driver, rid, DONE_TEXT, MAX_REPLY_ATTEMPTS):
        HISTORY.mark_replied(rid)
        print(f"[REPLIED] Quoted message & sent: {DONE_TEXT}")
        return True
    print("[WARN] File is archived, but the quoted confirmation could not be sent even after reload.")
    WLOG.write("INFO", "", rid, "archived, but confirmation reply could not be sent")
    return False


# =====================================================================
# FILE DOWNLOAD ENGINE (PDF / Excel / Word / Video) - isolated
# Strategy: arm a small JavaScript hook that intercepts WhatsApp's own
# blob download (anchor click), so the bytes are captured straight from
# browser memory and written to DOWNLOAD_FOLDER. The browser never opens
# a viewer or a preview tab. If interception is unavailable, the Firefox
# "save to disk" preferences act as a safety net.
# =====================================================================
DL_CHUNK_BYTES = 1_500_000      # bytes pulled from the browser per call
DL_TEMP_SUFFIXES = (".part", ".tmp", ".crdownload", ".download")

MIME_EXT = {
    "application/pdf": ".pdf",
    "application/vnd.openxmlformats-officedocument.spreadsheetml.sheet": ".xlsx",
    "application/vnd.ms-excel": ".xls",
    "text/csv": ".csv",
    "application/vnd.openxmlformats-officedocument.wordprocessingml.document": ".docx",
    "application/msword": ".doc",
    "video/mp4": ".mp4",
    "video/quicktime": ".mov",
    "video/x-msvideo": ".avi",
    "video/x-matroska": ".mkv",
    "video/webm": ".webm",
    "video/3gpp": ".3gp",
}
KNOWN_EXTS = tuple(set(MIME_EXT.values())) + (".m4v", ".wmv", ".flv")

DL_DOWNLOAD_ICON_CSS = (
    "[data-icon*='download'], "
    "button[aria-label*='Download' i], [role='button'][aria-label*='Download' i], "
    "[role='button'][aria-label*='تنزيل'], [role='button'][aria-label*='تحميل'], "
    "button[aria-label*='تنزيل'], button[aria-label*='تحميل']"
)

DL_MENU_ARROW_CSS = (
    "span[data-icon='down-context'], span[data-icon='ic-chevron-down'], "
    "[data-icon*='chevron-down'], [data-icon*='down-context'], "
    "button[aria-label*='Menu'], button[aria-label*='القائمة'], "
    "[role='button'][aria-label='Menu'], [role='button'][aria-label='القائمة']"
)

DL_HOOK_ARM_JS = r"""
try { if (window.__waPdfHook && window.__waPdfHook.disarm) { window.__waPdfHook.disarm(); } } catch (e) {}

var S = { captured: null, error: null, blobs: {}, blockedOpen: 0 };
var origCreate = URL.createObjectURL;
var origClick = HTMLAnchorElement.prototype.click;
var origDispatch = EventTarget.prototype.dispatchEvent;
var origOpen = window.open;

function isDownloadAnchor(a) {
  try {
    return a && a.tagName === 'A' && a.href && a.href.indexOf('blob:') === 0 && a.hasAttribute('download');
  } catch (e) { return false; }
}

function capture(a) {
  if (S.captured) { return; }
  var href = a.href;
  var name = a.getAttribute('download') || '';
  var known = S.blobs[href];
  var p = known ? Promise.resolve(known) : fetch(href).then(function (r) { return r.blob(); });
  p.then(function (blob) {
    S.captured = { name: name, type: blob.type, size: blob.size, blob: blob };
  }).catch(function (err) {
    S.error = String(err);
    try { origClick.call(a); } catch (e2) {}   // let the browser save it normally
  });
}

URL.createObjectURL = function (obj) {
  var u = origCreate.apply(this, arguments);
  try { if (obj instanceof Blob) { S.blobs[u] = obj; } } catch (e) {}
  return u;
};
HTMLAnchorElement.prototype.click = function () {
  if (isDownloadAnchor(this)) { capture(this); return; }
  return origClick.apply(this, arguments);
};
EventTarget.prototype.dispatchEvent = function (ev) {
  try {
    if (ev && ev.type === 'click' && this instanceof HTMLAnchorElement && isDownloadAnchor(this)) {
      capture(this);
      return true;
    }
  } catch (e) {}
  return origDispatch.apply(this, arguments);
};
window.open = function () { S.blockedOpen++; return null; };

S.disarm = function () {
  try { URL.createObjectURL = origCreate; } catch (e) {}
  try { HTMLAnchorElement.prototype.click = origClick; } catch (e) {}
  try { EventTarget.prototype.dispatchEvent = origDispatch; } catch (e) {}
  try { window.open = origOpen; } catch (e) {}
  try { delete window.__waPdfHook; } catch (e) { window.__waPdfHook = undefined; }
};
window.__waPdfHook = S;
return true;
"""


def _dl_click_element(driver, el):
    """Click an element normally, or via JavaScript if the normal click is blocked."""
    try:
        el.click()
        return True
    except Exception:
        pass
    try:
        driver.execute_script(
            "var e = arguments[0]; (e.closest('button, [role=button]') || e).click();", el
        )
        return True
    except Exception:
        return False


def _dl_click_menu_download(driver):
    """Click the 'Download' entry of the currently open message menu (never 'Open')."""
    time.sleep(jitter(0.5))
    candidates = driver.find_elements(
        By.XPATH,
        "//*[self::li or self::button or @role='button' or @role='menuitem']"
        "[contains(., 'Download') or contains(., 'تنزيل') or contains(., 'تحميل')]",
    )
    for el in candidates:
        try:
            label = " ".join((el.text or "").split())
            if el.is_displayed() and 0 < len(label) <= 20:
                if _dl_click_element(driver, el):
                    return True
        except Exception:
            pass
    return False


def _dl_get_bubble(driver, target_id):
    row = find_row_by_id(driver, target_id)
    if not row:
        return None, None
    bubbles = row.find_elements(By.CSS_SELECTOR, "div[data-id]")
    return row, (bubbles[0] if bubbles else row)


def _dl_trigger_card_icon(driver, target_id):
    """Click the small download arrow on the file card (does not open the file)."""
    row, bubble = _dl_get_bubble(driver, target_id)
    if not row:
        return False
    driver.execute_script("arguments[0].scrollIntoView({block: 'center'});", bubble)
    time.sleep(jitter(0.4))
    row = find_row_by_id(driver, target_id)
    if not row:
        return False
    for icon in row.find_elements(By.CSS_SELECTOR, DL_DOWNLOAD_ICON_CSS):
        if _dl_click_element(driver, icon):
            return True
    return False


def _dl_trigger_menu(driver, target_id):
    """Hover the message, open its dropdown arrow, click 'Download'."""
    row, bubble = _dl_get_bubble(driver, target_id)
    if not row:
        return False
    driver.execute_script("arguments[0].scrollIntoView({block: 'center'});", bubble)
    time.sleep(jitter(0.3))
    ActionChains(driver).move_to_element(bubble).perform()
    time.sleep(jitter(0.6))

    row = find_row_by_id(driver, target_id)
    if not row:
        return False
    for arrow in row.find_elements(By.CSS_SELECTOR, DL_MENU_ARROW_CSS):
        try:
            if not arrow.is_displayed():
                continue
            if not _dl_click_element(driver, arrow):
                continue
            time.sleep(jitter(0.5))
            if _dl_click_menu_download(driver):
                return True
            ActionChains(driver).send_keys(Keys.ESCAPE).perform()  # close only the menu we opened
            time.sleep(jitter(0.3))
        except Exception:
            pass
    return False


def _dl_trigger_context_menu(driver, target_id):
    """Right-click the message and pick 'Download' from the context menu."""
    row, bubble = _dl_get_bubble(driver, target_id)
    if not row:
        return False
    ActionChains(driver).move_to_element(bubble).context_click(bubble).perform()
    if _dl_click_menu_download(driver):
        return True
    ActionChains(driver).send_keys(Keys.ESCAPE).perform()  # close only the menu we opened
    time.sleep(jitter(0.3))
    return False


def _dl_stable_new_file(before_files, seen_sizes):
    """Safety net: detect a file the browser itself saved (ignores temp files, waits for stable size)."""
    try:
        current = set(os.listdir(DOWNLOAD_FOLDER))
    except Exception:
        return None
    for fname in current - before_files:
        if fname.lower().endswith(DL_TEMP_SUFFIXES):
            continue
        try:
            size = os.path.getsize(os.path.join(DOWNLOAD_FOLDER, fname))
        except Exception:
            continue
        if size > 0 and seen_sizes.get(fname) == size:
            return fname
        seen_sizes[fname] = size
    return None


def _dl_wait_for_result(driver, before_files, timeout):
    """Wait for either the intercepted blob ('blob') or a browser-saved file ('file')."""
    start = time.time()
    seen_sizes = {}
    while time.time() - start < timeout:
        try:
            state = driver.execute_script(
                "var s = window.__waPdfHook; return s ? {captured: !!s.captured, error: s.error || null} : null;"
            )
        except Exception:
            state = None
        if state and state.get("captured"):
            return "blob", None
        fname = _dl_stable_new_file(before_files, seen_sizes)
        if fname:
            return "file", fname
        time.sleep(jitter(0.5, 0.9, 1.4))
    return None, None


def _dl_unique_path(raw_name, mime, kind):
    """Build a safe, unique path with a proper extension inside DOWNLOAD_FOLDER."""
    name = re.sub(r'[\\/:*?"<>|\r\n\t]', "_", raw_name or "").strip().strip(".")
    if not name:
        name = f"{int(time.time())}_{'video' if kind == 'video' else 'document'}"
    ext = os.path.splitext(name)[1].lower()
    if ext not in KNOWN_EXTS:
        name += MIME_EXT.get((mime or "").lower(), ".mp4" if kind == "video" else ".pdf")
    base, ext = os.path.splitext(name)
    path = os.path.join(DOWNLOAD_FOLDER, name)
    counter = 1
    while os.path.exists(path):
        path = os.path.join(DOWNLOAD_FOLDER, f"{base}_{int(time.time())}_{counter}{ext}")
        counter += 1
    return path


def _signature_ok(head, ext):
    """Light magic-number check so we never report a broken/HTML-error file as archived."""
    ext = ext.lower()
    if not head:
        return False
    if ext == ".pdf":
        return b"%PDF" in head[:1024]
    if ext in (".xlsx", ".docx"):
        return head[:2] == b"PK"
    if ext in (".xls", ".doc"):
        return (head[:8] == b"\xd0\xcf\x11\xe0\xa1\xb1\x1a\xe1" or head[:2] == b"PK"
                or head[:5] == b"{\\rtf" or head.lstrip()[:1] == b"<")
    if ext in (".mp4", ".mov", ".m4v", ".3gp"):
        return b"ftyp" in head[:64] or head[4:8] in (b"moov", b"mdat", b"free", b"wide")
    if ext == ".avi":
        return head[:4] == b"RIFF"
    if ext in (".mkv", ".webm"):
        return head[:4] == b"\x1a\x45\xdf\xa3"
    return True


def _dl_save_captured_blob(driver, kind):
    """Stream the captured blob from the browser to disk in chunks and verify it."""
    info = driver.execute_script(
        "var c = window.__waPdfHook && window.__waPdfHook.captured;"
        "return c ? {name: c.name, size: c.size, type: c.type} : null;"
    )
    if not info or not info.get("size"):
        raise RuntimeError("Captured file data is empty.")

    total = int(info["size"])
    final_path = _dl_unique_path(info.get("name"), info.get("type"), kind)
    tmp_path = final_path + ".tmp"
    try:
        with open(tmp_path, "wb") as f:
            offset = 0
            while offset < total:
                end = min(offset + DL_CHUNK_BYTES, total)
                b64 = driver.execute_async_script(
                    """
                    var start = arguments[0], end = arguments[1], cb = arguments[2];
                    try {
                        var blob = window.__waPdfHook.captured.blob.slice(start, end);
                        var r = new FileReader();
                        r.onloadend = function () {
                            var s = r.result;
                            cb(typeof s === 'string' ? s.split(',')[1] : null);
                        };
                        r.onerror = function () { cb(null); };
                        r.readAsDataURL(blob);
                    } catch (e) { cb(null); }
                    """,
                    offset,
                    end,
                )
                if b64 is None:
                    raise RuntimeError(f"Failed reading bytes {offset}-{end} from the browser.")
                f.write(base64.b64decode(b64))
                offset = end
                b64 = None  # release the chunk immediately

        with open(tmp_path, "rb") as f:
            head = f.read(1024)
        ext = os.path.splitext(final_path)[1]
        if not _signature_ok(head, ext):
            raise RuntimeError(f"Captured data is not a valid {ext} file (bad header).")
        if os.path.getsize(tmp_path) != total:
            raise RuntimeError("File size on disk does not match the size received from the browser.")

        os.replace(tmp_path, final_path)
        return os.path.basename(final_path)
    finally:
        if os.path.exists(tmp_path):
            try:
                os.remove(tmp_path)
            except Exception:
                pass


def _dl_cleanup(driver, main_handle):
    """Close any stray tab/viewer a failed attempt may have opened, and return to WhatsApp."""
    try:
        for handle in driver.window_handles:
            if handle != main_handle:
                driver.switch_to.window(handle)
                driver.close()
        driver.switch_to.window(main_handle)
    except Exception as e:
        print(f"[DL][WARN] Tab cleanup issue: {e}")

    try:
        overlays = driver.find_elements(
            By.CSS_SELECTOR, "div[role='dialog'], div[data-animate-modal-popup='true']"
        )
        if any(o.is_displayed() for o in overlays):
            ActionChains(driver).send_keys(Keys.ESCAPE).perform()
            time.sleep(jitter(0.4))
    except Exception:
        pass


def _download_file_impl(driver, target_id, before_files, kind):
    main_handle = driver.current_window_handle
    if kind == "video":
        # A video not yet loaded in the browser first needs its card icon clicked (loads the media);
        # the dropdown "Download" then produces the actual file.
        strategies = [
            ("message dropdown menu", _dl_trigger_menu, 100),
            ("card download icon (loads media)", _dl_trigger_card_icon, 45),
            ("message dropdown menu (after load)", _dl_trigger_menu, 150),
            ("right-click context menu", _dl_trigger_context_menu, 60),
        ]
    else:
        strategies = [
            ("card download icon", _dl_trigger_card_icon, 75),
            ("message dropdown menu", _dl_trigger_menu, 75),
            ("right-click context menu", _dl_trigger_context_menu, 45),
        ]

    try:
        driver.set_script_timeout(60)
        driver.execute_script(DL_HOOK_ARM_JS)

        for label, trigger, timeout in strategies:
            try:
                if not driver.execute_script("return !!window.__waPdfHook;"):
                    driver.execute_script(DL_HOOK_ARM_JS)  # page was refreshed; re-arm
                triggered = trigger(driver, target_id)
            except Exception as e:
                print(f"[DL][WARN] Strategy '{label}' raised an error: {e}")
                triggered = False

            if not triggered:
                print(f"[DL] Strategy '{label}' not available, trying next...")
                continue

            print(f"[DL] Download triggered via {label}. Waiting for data (up to {timeout}s)...")
            result_kind, value = _dl_wait_for_result(driver, before_files, timeout)
            if result_kind == "blob":
                return _dl_save_captured_blob(driver, kind)
            if result_kind == "file":
                return value

            print(f"[DL][WARN] No file data received after '{label}'.")
            _dl_cleanup(driver, main_handle)

        return None
    finally:
        try:
            driver.execute_script(
                "try { if (window.__waPdfHook && window.__waPdfHook.disarm) { window.__waPdfHook.disarm(); } } catch (e) {}"
            )
        except Exception:
            pass
        _dl_cleanup(driver, main_handle)
        try:
            driver.set_script_timeout(30)
        except Exception:
            pass


def download_file_safely(driver, target_id, before_files, kind):
    """
    Download a document/video directly into DOWNLOAD_FOLDER without opening any viewer.
    Returns the saved file name, or None on failure. Never raises.
    """
    print(f"[DL] Starting direct {KIND_LABEL.get(kind, kind)} download (message: {str(target_id)[:30]}...)")
    try:
        result = _download_file_impl(driver, target_id, before_files, kind)
    except Exception as e:
        print(f"[DL][ERROR] Download failed safely, script continues: {e}")
        return None

    if not result:
        print("[DL][ERROR] All download strategies failed for this attempt.")
    return result


# =====================================================================
# ARCHIVING PIPELINE (inventory, retry, reply-by-request, main loop)
# =====================================================================
def _attempt_archive(driver, rid, kind, st, force=False):
    """One download attempt. Returns a list of file names verified on disk (empty = failed)."""
    if kind == "image":
        return archive_images(driver, rid, st.srcs, skip_saved=not force)

    before_files = set(os.listdir(DOWNLOAD_FOLDER))
    name = download_file_safely(driver, rid, before_files, kind)
    if name:
        path = os.path.join(DOWNLOAD_FOLDER, name)
        try:
            if os.path.isfile(path) and os.path.getsize(path) > 0:
                print(f"[SAVED] Verified on disk: {name}")
                return [name]
        except Exception:
            pass
    return []


def archive_with_retry(driver, rid, kind, st, force=False):
    """Up to MAX_ATTEMPTS attempts, RETRY_INTERVAL seconds apart. Returns (files, attempts_used)."""
    for attempt in range(1, MAX_ATTEMPTS + 1):
        files = _attempt_archive(driver, rid, kind, st, force)
        if files:
            return files, attempt
        WLOG.write("RETRY", kind, rid, f"attempt {attempt}/{MAX_ATTEMPTS} failed")
        if attempt < MAX_ATTEMPTS:
            print(f"[RETRY] Attempt {attempt}/{MAX_ATTEMPTS} failed. Retrying in {RETRY_INTERVAL} seconds...")
            time.sleep(RETRY_INTERVAL + random.uniform(0, 1.5))
    return [], MAX_ATTEMPTS


def pace_between_items(st):
    """Cool-down logic: short random gap per item, long rest after a burst."""
    now = time.time()
    if now - st.last_work > 300:
        st.burst = 0
    st.last_work = now
    st.burst += 1
    if st.fail_streak >= 5:
        print(f"[PACE] 5 files failed in a row. Resting {FAIL_STREAK_COOLDOWN}s before continuing.")
        WLOG.write("INFO", "", "", f"fail streak cool-down {FAIL_STREAK_COOLDOWN}s")
        time.sleep(FAIL_STREAK_COOLDOWN)
        st.fail_streak = 0
    elif st.burst >= BURST_SIZE:
        wait = random.uniform(*BURST_COOLDOWN)
        print(f"[PACE] {BURST_SIZE} items processed. Cooling down for {wait:.0f}s...")
        time.sleep(wait)
        st.burst = 0
    else:
        human_pause(*ITEM_GAP)
    gc.collect()


def process_target(driver, ids, kind, st, force=False):
    """Archive one message. Confirmation is sent only after files are verified on disk."""
    rid = ids[0]
    label = KIND_LABEL.get(kind, kind)
    print(f"\n[DETECTED] New {label} to archive. Waiting for media to settle...")

    # Let albums/media finish loading (image count must stabilise)
    prev_count = -1
    for _ in range(4):
        time.sleep(jitter(1.5))
        chk_row = find_row_by_id(driver, rid)
        cur_count = len(get_media_images_in_row(chk_row)) if chk_row else 0
        if cur_count > 0 and cur_count == prev_count:
            break
        prev_count = cur_count

    human_pause(0.8, 2.0)
    files, attempts = archive_with_retry(driver, rid, kind, st, force)

    if files:
        HISTORY.record(rid, "archived", kind, files, attempts)
        WLOG.write("ARCHIVED", kind, rid, ", ".join(files) + (f" (attempt {attempts})" if attempts > 1 else ""))
        st.fail_streak = 0
        human_pause(3, 6)   # natural gap between receiving the file and answering
        send_confirmation(driver, rid)
        return True

    HISTORY.record(rid, "pending_review", kind, attempts=attempts)
    WLOG.write("FAILED", kind, rid, f"could not download after {attempts} attempts; no confirmation sent")
    WLOG.write("PENDING", kind, rid, "left unarchived for later review")
    print(f"[FAILED] Could not verify {label} download. No confirmation sent. Marked 'pending review'.")
    st.fail_streak += 1
    reload_and_restore_chat(driver, f"{label} download failed {MAX_ATTEMPTS} consecutive times")
    return False


# ---- archive-by-reply ----------------------------------------------------
QUOTE_XPATH = (
    ".//*[@data-testid='quoted-message'] | "
    ".//*[contains(translate(@aria-label,'ABCDEFGHIJKLMNOPQRSTUVWXYZ','abcdefghijklmnopqrstuvwxyz'),'quoted')] | "
    ".//*[contains(@aria-label,'مقتبس')] | .//*[contains(@aria-label,'اقتباس')]"
)

JUMP_TARGET_JS = r"""
var exclude = arguments[0];
var main = document.querySelector('#main') || document.body;
var mr = main.getBoundingClientRect();
var cy = mr.top + mr.height / 2;
var best = null, bestDist = 1e9;
var rows = document.querySelectorAll("div[role='row']");
for (var i = 0; i < rows.length; i++) {
  var r = rows[i].getBoundingClientRect();
  if (r.height <= 0) { continue; }
  var ids = [];
  var els = rows[i].querySelectorAll('[data-id]');
  for (var j = 0; j < els.length; j++) {
    var d = els[j].getAttribute('data-id');
    if (d && ids.indexOf(d) < 0) { ids.push(d); }
  }
  if (!ids.length || ids.indexOf(exclude) >= 0) { continue; }
  var dist = (cy >= r.top && cy <= r.bottom) ? 0 : Math.min(Math.abs(r.top - cy), Math.abs(r.bottom - cy));
  if (dist < bestDist) { bestDist = dist; best = ids; }
}
return best;
"""


def click_quoted_message(driver, rid):
    """Click the quoted block inside a reply so WhatsApp jumps to the original message."""
    row = find_row_by_id(driver, rid)
    if not row:
        return False
    for el in row.find_elements(By.XPATH, QUOTE_XPATH)[:3]:
        try:
            driver.execute_script("arguments[0].scrollIntoView({block: 'center'});", el)
            time.sleep(jitter(0.4))
            ActionChains(driver).move_to_element(el).pause(random.uniform(0.15, 0.4)).click().perform()
            return True
        except Exception:
            try:
                driver.execute_script("arguments[0].click();", el)
                return True
            except Exception:
                pass
    return False


def locate_jump_target(driver, exclude_id):
    """The jumped-to message is centred in the pane; wait until the centred row is stable."""
    last = None
    for _ in range(6):
        try:
            ids = driver.execute_script(JUMP_TARGET_JS, exclude_id)
        except Exception:
            ids = None
        if ids and last and ids[0] == last[0]:
            return ids
        last = ids
        time.sleep(jitter(1.0))
    return last


def handle_archive_request(driver, trig_ids, st):
    """Reply containing 'أرشيف' -> jump to quoted message -> archive it -> confirm."""
    trig = trig_ids[0]
    print("\n[REQUEST] Archive request detected (reply with 'أرشيف'). Jumping to the quoted message...")
    WLOG.write("INFO", "request", trig, "archive-by-reply request detected")
    try:
        human_pause(1.0, 2.5)
        if not click_quoted_message(driver, trig):
            print("[REQUEST][WARN] Could not find/click the quoted block of this reply.")
            WLOG.write("FAILED", "request", trig, "quoted block not found or not clickable")
            return False

        time.sleep(jitter(2.0))
        target_ids = locate_jump_target(driver, trig)
        if not target_ids:
            print("[REQUEST][WARN] Could not identify the quoted (old) message after the jump.")
            WLOG.write("FAILED", "request", trig, "could not identify the jumped-to message")
            return False

        # Rows loaded by the jump are OLD rows: remember them so they are never mistaken for new messages
        infos = scan_rows(driver)
        for info in infos:
            for i in info["ids"]:
                st.seen.add(i)
        info = next((x for x in infos if target_ids[0] in x["ids"]), None)
        tids = info["ids"] if info else target_ids
        st.mark(tids)

        kind = classify_row(info) if info else None
        if kind is None:
            print("[REQUEST] The quoted message is not a supported file (image/PDF/Excel/Word/video). Skipped.")
            WLOG.write("SKIPPED", "request", trig, "quoted message is not a supported file type")
            HISTORY.mark_request(trig, "unsupported")
            return False

        done_id = next((i for i in tids if HISTORY.is_archived(i)), None)
        if done_id and HISTORY.files_exist(done_id):
            print("[REQUEST] This file is already archived (found in history).")
            WLOG.write("SKIPPED", kind, done_id, "archive request: already archived, file exists on disk")
            if not HISTORY.is_replied(done_id):
                human_pause(2, 4)
                send_confirmation(driver, tids[0])
            HISTORY.mark_request(trig, "already archived")
            return True

        ok = process_target(driver, tids, kind, st, force=True)
        if ok:
            HISTORY.mark_request(trig, "archived")
        return ok
    finally:
        scroll_to_bottom(driver)


# ---- planning ------------------------------------------------------------
def plan_actions(infos, st, startup=False):
    """
    Inventory + decision step. Returns (actions, stats).
    actions: ("file", ids, kind) or ("request", ids), in chat order.
    A row is a candidate if backlog mode is on, or if it appeared AFTER everything already seen
    (a genuinely new message). Rows loaded by scrolling/jumping to old messages are never 'new'.
    """
    actions = []
    stats = {"targets": 0, "archived": 0, "queued": 0, "requests": 0}

    last_seen_idx = -1
    if not startup:
        for k, info in enumerate(infos):
            if any(i in st.seen for i in info["ids"]):
                last_seen_idx = k

    for k, info in enumerate(infos):
        ids = info["ids"]
        rid = ids[0]

        if not startup and k > last_seen_idx and not any(i in st.seen for i in ids):
            for i in ids:
                st.fresh.add(i)

        if any(i in st.processed for i in ids):
            continue

        own = info.get("own", "")
        norm = normalize_ar(own)

        if DONE_NORM in norm:                       # our own (or anyone's) confirmation message
            st.mark(ids)
            continue

        candidate = st.backlog or any(i in st.fresh for i in ids)

        # Archive-by-reply request
        if info.get("quoted") and any(w in norm for w in TRIGGER_WORDS):
            if HISTORY.request_done(rid) or not candidate:
                st.mark(ids)
            else:
                stats["requests"] += 1
                actions.append(("request", ids))
            continue

        kind = classify_row(info)
        if kind is None:
            continue
        stats["targets"] += 1

        if any(HISTORY.is_archived(i) for i in ids):    # inventory: skip what is already archived
            stats["archived"] += 1
            st.mark(ids)
            st.add_srcs(info.get("imgs", []))
            if rid not in st.skip_logged:
                st.skip_logged.add(rid)
                WLOG.write("SKIPPED", kind, rid, "already archived (found in history)")
            continue

        if kind == "image" and not [s for s in info.get("imgs", []) if s not in st.srcs]:
            st.mark(ids)
            continue

        if not candidate:                               # old file, backlog mode off
            st.mark(ids)
            st.add_srcs(info.get("imgs", []))
            continue

        stats["queued"] += 1
        actions.append(("file", ids, kind))

    for info in infos:
        for i in info["ids"]:
            st.seen.add(i)
    return actions, stats


def execute_action(driver, act, st):
    try:
        if act[0] == "request":
            handle_archive_request(driver, act[1], st)
        else:
            process_target(driver, act[1], act[2], st)
    finally:
        st.mark(act[1])
        fresh_row = find_row_by_id(driver, act[1][0])
        if fresh_row:
            st.mark(get_row_ids(fresh_row))
    pace_between_items(st)


def run_bot():
    print("=======================================================")
    print("[INFO] Launching Official Mozilla Firefox with persistent profile...")
    print(f"[INFO] Profile folder: {PROFILE_FOLDER}")
    driver = webdriver.Firefox(options=options)
    driver.get("https://web.whatsapp.com")
    print("[INFO] Scan QR code if first time (session will be saved). Open target chat.")
    print("=======================================================")

    while True:
        if driver.find_elements(By.CSS_SELECTOR, "footer div[contenteditable='true']"):
            break
        time.sleep(1)

    time.sleep(jitter(3.0))
    WLOG.write("INFO", "", "", "session started")

    st = BotState(ARCHIVE_BACKLOG)
    remember_chat(driver)

    # ---- Inventory of what is already loaded in the chat -------------------
    infos = scan_rows(driver)
    next_actions, stats = plan_actions(infos, st, startup=True)
    infos = None
    summary = (
        f"inventory: target files={stats['targets']}, already archived={stats['archived']}, "
        f"to archive now={stats['queued']}, archive requests={stats['requests']}, "
        f"backlog mode={'on' if st.backlog else 'off'}"
    )
    print(f"[INVENTORY] {summary}")
    WLOG.write("INFO", "", "", summary)
    print("[READY] Waiting for NEW images, PDFs, Excel, Word, videos and 'أرشيف' replies...")

    cycle = 0
    idle = 0
    while True:
        try:
            if next_actions:
                actions, next_actions = next_actions, []
            else:
                cycle += 1
                if cycle % 12 == 0:   # cheap chat-switch detection
                    title = get_active_chat_title(driver)
                    if title and CURRENT_CHAT["title"] and title != CURRENT_CHAT["title"]:
                        print(f"[INFO] Chat changed to '{title}'. Re-running inventory for it.")
                        CURRENT_CHAT["title"] = title
                        actions, stats = plan_actions(scan_rows(driver), st, startup=True)
                        WLOG.write("INFO", "", "", f"chat changed to '{title}'; queued={stats['queued']}")
                    else:
                        if title:
                            CURRENT_CHAT["title"] = title
                        actions, _ = plan_actions(scan_rows(driver), st)
                else:
                    actions, _ = plan_actions(scan_rows(driver), st)

            for act in actions:
                execute_action(driver, act, st)

            if actions:
                idle = 0
                gc.collect()
            else:
                idle += 1
                if idle % 200 == 0:
                    gc.collect()

        except Exception as e:
            print(f"[ERROR] Loop exception: {e}")
            time.sleep(jitter(3.0))

        delay = min(POLL_BASE + idle * 0.1, POLL_MAX)
        time.sleep(delay * random.uniform(0.85, 1.25))


# =====================================================================
# DESKTOP GUI WRAPPER
# Everything below only *connects* the core code above to a UI:
#   - print()/stderr  -> on-screen console
#   - DOWNLOAD_FOLDER -> Save Folder selector (settings.json)
#   - "[SAVED] ..." log lines -> live counters + saved-files list
#   - run_bot()       -> background daemon thread with a threading.Event stop flag
# =====================================================================
APP_TITLE = "WhatsApp Archiver"
FOOTER_TEXT = "Copyright © Mostafa Adel"
SETTINGS_PATH = os.path.join(APP_DIR, "settings.json")
DEFAULT_SAVE_DIR = DOWNLOAD_FOLDER
DEFAULT_GEOMETRY = "1000x820"
IMAGE_EXTS = (".png", ".jpg", ".jpeg", ".webp")
OFFICE_EXTS = (".xlsx", ".xls", ".csv", ".docx", ".doc")
VIDEO_EXTS = (".mp4", ".mov", ".avi", ".mkv", ".webm", ".3gp", ".m4v", ".wmv", ".flv")
LIST_EXTS = IMAGE_EXTS + (".pdf",) + OFFICE_EXTS + VIDEO_EXTS
COUNTER_KEYS = ("total", "images", "pdfs", "office", "videos")
MAX_CONSOLE_LINES = 5000
SAVED_LINE_RE = re.compile(r"^\s*\[SAVED\].*?Verified on disk:\s*(.+?)\s*$")


def _new_counter():
    return {k: 0 for k in COUNTER_KEYS}


def _category(name):
    low = name.lower()
    if low.endswith(".pdf"):
        return "pdfs"
    if low.endswith(OFFICE_EXTS):
        return "office"
    if low.endswith(VIDEO_EXTS):
        return "videos"
    if low.endswith(IMAGE_EXTS):
        return "images"
    return None


def _type_label(name):
    low = name.lower()
    if low.endswith(".pdf"):
        return "PDF"
    if low.endswith((".xlsx", ".xls", ".csv")):
        return "Excel"
    if low.endswith((".docx", ".doc")):
        return "Word"
    if low.endswith(VIDEO_EXTS):
        return "Video"
    return "Image"


# ---------------------------------------------------------------------
# settings.json (silent auto-save, safe fallback to defaults)
# ---------------------------------------------------------------------
def _default_settings():
    return {
        "save_dir": DEFAULT_SAVE_DIR,
        "auto_start": False,
        "minimize_to_tray_on_close": True,
        "archive_backlog": True,
        "geometry": "",
        "lifetime": _new_counter(),
    }


def _valid_geometry(geo):
    if not isinstance(geo, str):
        return False
    if not re.match(r"^\d+x\d+([+-]-?\d+){2}$", geo):
        return False
    w, h, x, y = (int(n) for n in re.findall(r"-?\d+", geo))
    return w >= 600 and h >= 500 and abs(x) <= 8000 and abs(y) <= 8000


def load_settings():
    """Return (settings, notice). Any problem falls back to clean defaults."""
    settings = _default_settings()
    notice = None
    try:
        with open(SETTINGS_PATH, "r", encoding="utf-8") as f:
            data = json.load(f)
        if not isinstance(data, dict):
            raise ValueError("settings root is not a JSON object")

        if isinstance(data.get("save_dir"), str) and data["save_dir"].strip():
            settings["save_dir"] = os.path.normpath(data["save_dir"].strip())
        for key in ("auto_start", "minimize_to_tray_on_close", "archive_backlog"):
            if isinstance(data.get(key), bool):
                settings[key] = data[key]
        if _valid_geometry(data.get("geometry")):
            settings["geometry"] = data["geometry"]
        life = data.get("lifetime")
        if isinstance(life, dict):
            for key in COUNTER_KEYS:
                val = life.get(key)
                if isinstance(val, int) and not isinstance(val, bool) and val >= 0:
                    settings["lifetime"][key] = val
    except FileNotFoundError:
        pass  # first launch: defaults are used and the file is created on the first change
    except Exception as e:
        settings = _default_settings()
        notice = f"[GUI][WARN] settings.json is corrupted ({e}). Using clean defaults."
    return settings, notice


_settings_warned = False


def save_settings(settings):
    """Atomically write settings.json. Never raises."""
    global _settings_warned
    tmp_path = SETTINGS_PATH + ".tmp"
    try:
        with open(tmp_path, "w", encoding="utf-8") as f:
            json.dump(settings, f, indent=2, ensure_ascii=False)
        os.replace(tmp_path, SETTINGS_PATH)
        return True
    except Exception as e:
        if not _settings_warned:
            _settings_warned = True
            print(f"[GUI][WARN] Could not write settings.json: {e}")
        return False


# ---------------------------------------------------------------------
# print() -> UI console redirection
# ---------------------------------------------------------------------
class _ConsoleStream:
    """File-like object that forwards everything written to it to the UI thread via a queue."""

    encoding = "utf-8"

    def __init__(self, ui_queue):
        self._queue = ui_queue
        self._buffer = ""
        self._lock = threading.Lock()

    def write(self, text):
        if not text:
            return 0
        if not isinstance(text, str):
            text = str(text)
        self._queue.put(("log", text))
        with self._lock:
            self._buffer += text
            while "\n" in self._buffer:
                line, self._buffer = self._buffer.split("\n", 1)
                match = SAVED_LINE_RE.match(line)
                if match:
                    self._queue.put(("saved", match.group(1)))
        return len(text)

    def flush(self):
        pass

    def isatty(self):
        return False


# ---------------------------------------------------------------------
# Background thread plumbing
# ---------------------------------------------------------------------
class _StopBot(BaseException):
    """Raised inside the bot thread to leave run_bot() cleanly.
    Derives from BaseException so the core's `except Exception` blocks cannot swallow it."""


_bot_state = {"thread": None, "driver": None, "stop_event": None}
_real_sleep = time.sleep
_real_firefox = webdriver.Firefox


def _stoppable_sleep(seconds):
    """time.sleep replacement: in the bot thread it wakes up quickly when the stop flag is set."""
    if threading.current_thread() is not _bot_state.get("thread"):
        return _real_sleep(seconds)
    stop_event = _bot_state.get("stop_event")
    remaining = float(seconds)
    while remaining > 0:
        if stop_event is not None and stop_event.is_set():
            raise _StopBot()
        step = min(0.2, remaining)
        _real_sleep(step)
        remaining -= step
    if stop_event is not None and stop_event.is_set():
        raise _StopBot()


def _tracked_firefox(*args, **kwargs):
    """Same as webdriver.Firefox, but remembers the driver so the GUI can close the browser on Stop."""
    drv = _real_firefox(*args, **kwargs)
    _bot_state["driver"] = drv
    return drv


def _install_hooks():
    time.sleep = _stoppable_sleep
    webdriver.Firefox = _tracked_firefox


def _quit_driver():
    drv = _bot_state.get("driver")
    _bot_state["driver"] = None
    if drv is not None:
        try:
            drv.quit()
            print("[GUI] Browser closed.")
        except Exception:
            pass


def _bot_worker(ui_queue):
    try:
        run_bot()
    except _StopBot:
        _bot_state["thread"] = None  # no more interruptions while cleaning up
        print("[GUI] Stop requested. Script stopped.")
        WLOG.write("INFO", "", "", "session stopped by user")
    except Exception as e:
        print(f"[GUI][ERROR] Script terminated unexpectedly: {e}")
        WLOG.write("INFO", "", "", f"session terminated unexpectedly: {e}")
    finally:
        _bot_state["thread"] = None
        _quit_driver()
        ui_queue.put(("stopped", None))


# ---------------------------------------------------------------------
# Small helpers
# ---------------------------------------------------------------------
def _fmt_size(num):
    num = float(num)
    for unit in ("B", "KB", "MB", "GB"):
        if num < 1024 or unit == "GB":
            return f"{num:.0f} {unit}" if unit == "B" else f"{num:.1f} {unit}"
        num /= 1024


def _open_path(path):
    """Open a file/folder with the default viewer (Windows: os.startfile)."""
    try:
        if not os.path.exists(path):
            print(f"[GUI][WARN] Path does not exist: {path}")
            return
        if hasattr(os, "startfile"):
            os.startfile(path)
        elif sys.platform == "darwin":
            subprocess.Popen(["open", path])
        else:
            subprocess.Popen(["xdg-open", path])
    except Exception as e:
        print(f"[GUI][ERROR] Could not open '{path}': {e}")


def _make_tray_image():
    img = Image.new("RGBA", (64, 64), (0, 0, 0, 0))
    d = ImageDraw.Draw(img)
    d.rounded_rectangle((4, 4, 60, 60), radius=14, fill=(37, 211, 102, 255))
    d.rectangle((20, 14, 44, 50), fill=(255, 255, 255, 255))
    d.polygon([(34, 14), (44, 24), (34, 24)], fill=(205, 205, 205, 255))
    for y in (31, 37, 43):
        d.line((25, y, 39, y), fill=(37, 211, 102, 255), width=2)
    return img


# ---------------------------------------------------------------------
# Main window
# ---------------------------------------------------------------------
class ArchiverApp(ctk.CTk):
    def __init__(self):
        super().__init__()
        self.title(APP_TITLE)
        self.minsize(860, 640)

        self.ui_queue = queue.Queue()
        self.stop_event = threading.Event()
        self.bot_thread = None
        self.tray = None
        self._closing = False
        self._stopping = False
        self._geo_job = None
        self._file_paths = {}
        self._files_signature = None
        self.session = _new_counter()

        # Redirect print()/errors to the on-screen console as early as possible
        self._orig_stdout, self._orig_stderr = sys.stdout, sys.stderr
        self._stream = _ConsoleStream(self.ui_queue)
        sys.stdout = self._stream
        sys.stderr = self._stream

        self.settings, notice = load_settings()
        if not self._ensure_dir(self.settings["save_dir"]):
            print(f"[GUI][WARN] Save folder is not usable: {self.settings['save_dir']}. Using default folder.")
            self.settings["save_dir"] = DEFAULT_SAVE_DIR
            self._ensure_dir(DEFAULT_SAVE_DIR)
        self._apply_save_dir_to_core()

        self.geometry(self.settings["geometry"] or DEFAULT_GEOMETRY)
        self._build_ui()

        self.protocol("WM_DELETE_WINDOW", self._on_close_clicked)
        self.bind("<Configure>", self._on_configure)
        self.after(300, self._set_window_icon)

        if notice:
            print(notice)
        print("=======================================================")
        print(f"[GUI] {APP_TITLE} is ready.")
        print(f"[GUI] Save folder: {self.settings['save_dir']}")
        print(f"[GUI] Weekly logs: {LOG_FOLDER}")
        print("=======================================================")

        self._update_counter_labels()
        self.refresh_files(force=True)
        self.after(100, self._poll_queue)
        self.after(4000, self._periodic_refresh)

        if self.settings["auto_start"]:
            print("[GUI] Auto-Start is enabled. Starting the script...")
            self.after(700, self.start_bot)

    # ------------------------------ UI ------------------------------
    def _build_ui(self):
        pad = 12
        self.grid_columnconfigure(0, weight=1)
        self.grid_rowconfigure(4, weight=3)
        self.grid_rowconfigure(5, weight=2)

        # Row 0: control buttons
        bar = ctk.CTkFrame(self, fg_color="transparent")
        bar.grid(row=0, column=0, sticky="ew", padx=pad, pady=(pad, 4))
        self.btn_start = ctk.CTkButton(
            bar, text="Start", width=110, fg_color="#2e8b57", hover_color="#256f46", command=self.toggle_bot
        )
        self.btn_start.pack(side="left")
        ctk.CTkButton(
            bar, text="Clear Console", width=120, fg_color="#4a4a4a", hover_color="#5a5a5a", command=self.clear_console
        ).pack(side="left", padx=(8, 0))
        ctk.CTkButton(
            bar, text="Minimize to Tray", width=140, fg_color="#4a4a4a", hover_color="#5a5a5a", command=self.hide_to_tray
        ).pack(side="right")

        # Row 1: status + counters
        stat = ctk.CTkFrame(self)
        stat.grid(row=1, column=0, sticky="ew", padx=pad, pady=4)
        stat.grid_columnconfigure(1, weight=1)
        self.lbl_status = ctk.CTkLabel(
            stat, text="● Stopped", text_color="#e74c3c", width=120, anchor="w",
            font=ctk.CTkFont(size=14, weight="bold"),
        )
        self.lbl_status.grid(row=0, column=0, padx=(12, 6), pady=(8, 2), sticky="w")
        self.lbl_session = ctk.CTkLabel(stat, text="", anchor="w", font=ctk.CTkFont(family="Consolas", size=13))
        self.lbl_session.grid(row=0, column=1, padx=6, pady=(8, 2), sticky="w")
        ctk.CTkButton(
            stat, text="Reset", width=56, height=24, fg_color="#4a4a4a", hover_color="#5a5a5a",
            command=self.reset_session_counter,
        ).grid(row=0, column=2, padx=(6, 12), pady=(8, 2))
        self.lbl_lifetime = ctk.CTkLabel(
            stat, text="", anchor="w", text_color="#9a9a9a", font=ctk.CTkFont(family="Consolas", size=12)
        )
        self.lbl_lifetime.grid(row=1, column=1, padx=6, pady=(0, 8), sticky="w")
        ctk.CTkButton(
            stat, text="Reset", width=56, height=24, fg_color="#4a4a4a", hover_color="#5a5a5a",
            command=self.reset_lifetime_counter,
        ).grid(row=1, column=2, padx=(6, 12), pady=(0, 8))

        # Row 2: save folder
        folder = ctk.CTkFrame(self, fg_color="transparent")
        folder.grid(row=2, column=0, sticky="ew", padx=pad, pady=4)
        folder.grid_columnconfigure(1, weight=1)
        ctk.CTkLabel(folder, text="Save Folder:").grid(row=0, column=0, padx=(0, 8))
        self.var_dir = tk.StringVar(self, value=self.settings["save_dir"])
        self.entry_dir = ctk.CTkEntry(folder, textvariable=self.var_dir)
        self.entry_dir.grid(row=0, column=1, sticky="ew")
        try:
            self.entry_dir.configure(state="readonly")
        except Exception:
            self.entry_dir.configure(state="disabled")
        ctk.CTkButton(folder, text="Browse", width=80, command=self.browse_folder).grid(row=0, column=2, padx=(8, 0))
        ctk.CTkButton(folder, text="Open Folder", width=100, command=self.open_folder).grid(row=0, column=3, padx=(8, 0))
        ctk.CTkButton(folder, text="Open Logs", width=90, command=self.open_logs).grid(row=0, column=4, padx=(8, 0))

        # Row 3: options (auto-saved immediately)
        opts = ctk.CTkFrame(self, fg_color="transparent")
        opts.grid(row=3, column=0, sticky="ew", padx=pad, pady=4)
        self.var_auto = tk.BooleanVar(self, value=self.settings["auto_start"])
        self.var_tray = tk.BooleanVar(self, value=self.settings["minimize_to_tray_on_close"])
        self.var_backlog = tk.BooleanVar(self, value=self.settings["archive_backlog"])
        ctk.CTkCheckBox(
            opts, text="Auto-Start on Launch", variable=self.var_auto, command=self._on_option_changed
        ).pack(side="left")
        ctk.CTkCheckBox(
            opts, text="Minimize to Tray on Close (X)", variable=self.var_tray, command=self._on_option_changed
        ).pack(side="left", padx=(24, 0))
        ctk.CTkCheckBox(
            opts, text="Archive unarchived files already in chat (on Start)", variable=self.var_backlog,
            command=self._on_option_changed,
        ).pack(side="left", padx=(24, 0))

        # Row 4: console
        cframe = ctk.CTkFrame(self, fg_color="#0C0C0C", corner_radius=6)
        cframe.grid(row=4, column=0, sticky="nsew", padx=pad, pady=4)
        cframe.grid_rowconfigure(0, weight=1)
        cframe.grid_columnconfigure(0, weight=1)
        self.console = tk.Text(
            cframe, bg="#0C0C0C", fg="#00FF00", insertbackground="#00FF00", font=("Consolas", 10),
            wrap="word", borderwidth=0, highlightthickness=0, padx=8, pady=6,
            selectbackground="#1f6aa5", state="disabled",
        )
        self.console.grid(row=0, column=0, sticky="nsew", padx=(2, 0), pady=2)
        self.console.bind("<Button-1>", lambda e: self.console.focus_set())
        csb = ctk.CTkScrollbar(cframe, command=self.console.yview)
        csb.grid(row=0, column=1, sticky="ns", pady=2)
        self.console.configure(yscrollcommand=csb.set)

        # Row 5: saved files list
        files = ctk.CTkFrame(self)
        files.grid(row=5, column=0, sticky="nsew", padx=pad, pady=4)
        files.grid_rowconfigure(1, weight=1)
        files.grid_columnconfigure(0, weight=1)
        head = ctk.CTkFrame(files, fg_color="transparent")
        head.grid(row=0, column=0, columnspan=2, sticky="ew", padx=8, pady=(6, 2))
        self.lbl_files = ctk.CTkLabel(head, text="Saved Files (0)", font=ctk.CTkFont(size=13, weight="bold"))
        self.lbl_files.pack(side="left")
        ctk.CTkButton(head, text="Open File", width=90, command=self.open_selected_file).pack(side="right")
        ctk.CTkButton(
            head, text="Refresh", width=80, fg_color="#4a4a4a", hover_color="#5a5a5a",
            command=lambda: self.refresh_files(force=True),
        ).pack(side="right", padx=(0, 8))

        style = ttk.Style(self)
        try:
            style.theme_use("clam")
        except Exception:
            pass
        style.configure(
            "Files.Treeview", background="#1b1b1b", fieldbackground="#1b1b1b", foreground="#e6e6e6",
            rowheight=24, borderwidth=0, font=("Segoe UI", 10),
        )
        style.configure(
            "Files.Treeview.Heading", background="#2b2b2b", foreground="#ffffff", relief="flat",
            font=("Segoe UI", 10, "bold"),
        )
        style.map(
            "Files.Treeview", background=[("selected", "#1f6aa5")], foreground=[("selected", "#ffffff")]
        )
        style.map("Files.Treeview.Heading", background=[("active", "#3a3a3a")])

        self.tree = ttk.Treeview(
            files, columns=("name", "type", "size", "modified"), show="headings",
            selectmode="browse", style="Files.Treeview",
        )
        for col, text, width, anchor, stretch in (
            ("name", "File Name", 380, "w", True),
            ("type", "Type", 70, "center", False),
            ("size", "Size", 90, "center", False),
            ("modified", "Saved At", 160, "center", False),
        ):
            self.tree.heading(col, text=text, anchor="w" if anchor == "w" else "center")
            self.tree.column(col, width=width, anchor=anchor, stretch=stretch)
        self.tree.grid(row=1, column=0, sticky="nsew", padx=(8, 0), pady=(0, 8))
        self.tree.bind("<Double-1>", self._on_tree_double_click)
        tsb = ctk.CTkScrollbar(files, command=self.tree.yview)
        tsb.grid(row=1, column=1, sticky="ns", padx=(0, 6), pady=(0, 8))
        self.tree.configure(yscrollcommand=tsb.set)

        # Row 6: footer
        ctk.CTkLabel(
            self, text=FOOTER_TEXT, text_color="#7a7a7a", font=ctk.CTkFont(size=11)
        ).grid(row=6, column=0, pady=(2, 8))

    def _set_window_icon(self):
        try:
            self._icon_photo = ImageTk.PhotoImage(_make_tray_image())
            self.iconphoto(False, self._icon_photo)
        except Exception:
            pass

    # ------------------------- settings events -------------------------
    def _ensure_dir(self, path):
        try:
            os.makedirs(path, exist_ok=True)
            return os.path.isdir(path)
        except Exception:
            return False

    def _apply_save_dir_to_core(self):
        """Point the core code at the selected save folder and backlog option."""
        global DOWNLOAD_FOLDER, ARCHIVE_BACKLOG
        DOWNLOAD_FOLDER = self.settings["save_dir"]
        ARCHIVE_BACKLOG = bool(self.settings.get("archive_backlog", True))
        try:
            options.set_preference("browser.download.dir", DOWNLOAD_FOLDER)
        except Exception as e:
            print(f"[GUI][WARN] Could not update browser download folder preference: {e}")

    def _on_option_changed(self):
        self.settings["auto_start"] = bool(self.var_auto.get())
        self.settings["minimize_to_tray_on_close"] = bool(self.var_tray.get())
        self.settings["archive_backlog"] = bool(self.var_backlog.get())
        save_settings(self.settings)
        self._apply_save_dir_to_core()

    def _on_configure(self, event):
        if event.widget is not self:
            return
        if self._geo_job is not None:
            try:
                self.after_cancel(self._geo_job)
            except Exception:
                pass
        self._geo_job = self.after(600, self._flush_geometry)

    def _flush_geometry(self):
        self._geo_job = None
        try:
            if self.state() == "normal":
                geo = self.geometry()
                if _valid_geometry(geo) and geo != self.settings["geometry"]:
                    self.settings["geometry"] = geo
                    save_settings(self.settings)
        except Exception:
            pass

    # --------------------------- folder actions ---------------------------
    def browse_folder(self):
        chosen = filedialog.askdirectory(
            initialdir=self.settings["save_dir"], title="Select Save Folder", parent=self
        )
        if not chosen:
            return
        chosen = os.path.normpath(chosen)
        if not self._ensure_dir(chosen):
            print(f"[GUI][ERROR] Cannot use this folder: {chosen}")
            return
        self.settings["save_dir"] = chosen
        self.var_dir.set(chosen)
        save_settings(self.settings)
        self._apply_save_dir_to_core()
        print(f"[GUI] Save folder changed to: {chosen}")
        if self._bot_is_running():
            print("[GUI] New files go to the new folder now. Browser-level fallback downloads switch on the next Start.")
        self.refresh_files(force=True)

    def open_folder(self):
        self._ensure_dir(self.settings["save_dir"])
        _open_path(self.settings["save_dir"])

    def open_logs(self):
        self._ensure_dir(LOG_FOLDER)
        _open_path(LOG_FOLDER)

    # --------------------------- bot control ---------------------------
    def _bot_is_running(self):
        return self.bot_thread is not None and self.bot_thread.is_alive()

    def toggle_bot(self):
        if self._bot_is_running():
            self.stop_bot()
        else:
            self.start_bot()

    def start_bot(self):
        if self._bot_is_running() or self._stopping:
            return
        self._apply_save_dir_to_core()
        self.stop_event.clear()
        thread = threading.Thread(target=_bot_worker, args=(self.ui_queue,), daemon=True, name="WhatsAppBot")
        _bot_state["thread"] = thread
        _bot_state["stop_event"] = self.stop_event
        _bot_state["driver"] = None
        self.bot_thread = thread
        self._set_status("Running")
        print("[GUI] Starting the script...")
        thread.start()

    def stop_bot(self):
        thread = self.bot_thread
        if thread is None or not thread.is_alive() or self._stopping:
            return
        self._stopping = True
        self.stop_event.set()
        self._set_status("Stopping...")
        print("[GUI] Stopping... (the browser will close in a moment)")

        def watchdog():
            thread.join(timeout=6)
            if thread.is_alive():  # worker is stuck inside a long browser call: close the browser to unblock it
                _quit_driver()

        threading.Thread(target=watchdog, daemon=True, name="StopWatchdog").start()

    def _on_bot_stopped(self):
        self._stopping = False
        self.bot_thread = None
        if not self._closing:
            self._set_status("Stopped")

    def _set_status(self, state):
        if state == "Running":
            self.lbl_status.configure(text="● Running", text_color="#2ecc71")
            self.btn_start.configure(text="Stop", state="normal", fg_color="#c0392b", hover_color="#a93226")
        elif state == "Stopping...":
            self.lbl_status.configure(text="● Stopping...", text_color="#f39c12")
            self.btn_start.configure(text="Stopping...", state="disabled")
        else:
            self.lbl_status.configure(text="● Stopped", text_color="#e74c3c")
            self.btn_start.configure(text="Start", state="normal", fg_color="#2e8b57", hover_color="#256f46")

    # ------------------------ console + counters ------------------------
    def clear_console(self):
        self.console.configure(state="normal")
        self.console.delete("1.0", "end")
        self.console.configure(state="disabled")

    def _append_console(self, text):
        at_bottom = self.console.yview()[1] >= 0.999
        self.console.configure(state="normal")
        self.console.insert("end", text)
        total_lines = int(self.console.index("end-1c").split(".")[0])
        if total_lines > MAX_CONSOLE_LINES:
            self.console.delete("1.0", f"{total_lines - MAX_CONSOLE_LINES}.0")
        self.console.configure(state="disabled")
        if at_bottom:
            self.console.see("end")

    @staticmethod
    def _counter_text(c):
        return (f"Total: {c['total']} | Images: {c['images']} | PDFs: {c['pdfs']} | "
                f"Office: {c['office']} | Videos: {c['videos']}")

    def _update_counter_labels(self):
        self.lbl_session.configure(text=self._counter_text(self.session))
        self.lbl_lifetime.configure(text="All-time  " + self._counter_text(self.settings["lifetime"]))

    def reset_session_counter(self):
        self.session = _new_counter()
        self._update_counter_labels()

    def reset_lifetime_counter(self):
        self.settings["lifetime"] = _new_counter()
        save_settings(self.settings)
        self._update_counter_labels()

    def _on_file_saved(self, filename):
        cat = _category(filename)
        for counter in (self.session, self.settings["lifetime"]):
            counter["total"] += 1
            if cat:
                counter[cat] += 1
        self._update_counter_labels()
        save_settings(self.settings)
        self.after(400, self.refresh_files)

    # ------------------------- queue from threads -------------------------
    def _poll_queue(self):
        if self._closing:
            return
        chunks = []
        try:
            for _ in range(2000):
                kind, payload = self.ui_queue.get_nowait()
                if kind == "log":
                    chunks.append(payload)
                elif kind == "saved":
                    self._on_file_saved(payload)
                elif kind == "stopped":
                    self._on_bot_stopped()
                elif kind == "tray_show":
                    self.show_window()
                elif kind == "tray_exit":
                    if chunks:
                        self._append_console("".join(chunks))
                        chunks = []
                    self.exit_app()
                    return
        except queue.Empty:
            pass
        if chunks:
            self._append_console("".join(chunks))
        self.after(100, self._poll_queue)

    # --------------------------- saved files list ---------------------------
    def _selected_path(self):
        sel = self.tree.selection()
        return self._file_paths.get(sel[0]) if sel else None

    def refresh_files(self, force=False):
        folder = self.settings["save_dir"]
        entries = []
        try:
            with os.scandir(folder) as it:
                for entry in it:
                    if entry.is_file() and entry.name.lower().endswith(LIST_EXTS):
                        st = entry.stat()
                        entries.append((entry.name, entry.path, st.st_mtime, st.st_size))
        except Exception:
            entries = []
        entries.sort(key=lambda e: e[2], reverse=True)  # newest first

        signature = (folder, tuple((n, m, s) for n, _, m, s in entries))
        if not force and signature == self._files_signature:
            return
        self._files_signature = signature

        selected = self._selected_path()
        self.tree.delete(*self.tree.get_children())
        self._file_paths = {}
        for idx, (name, path, mtime, size) in enumerate(entries):
            iid = str(idx)
            self._file_paths[iid] = path
            self.tree.insert(
                "", "end", iid=iid,
                values=(name, _type_label(name), _fmt_size(size),
                        datetime.fromtimestamp(mtime).strftime("%Y-%m-%d %H:%M:%S")),
            )
            if path == selected:
                self.tree.selection_set(iid)
        self.lbl_files.configure(text=f"Saved Files ({len(entries)})")

    def _periodic_refresh(self):
        if self._closing:
            return
        self.refresh_files()
        self.after(4000, self._periodic_refresh)

    def _on_tree_double_click(self, event):
        row = self.tree.identify_row(event.y)
        if not row:
            return
        self.tree.selection_set(row)
        self.open_selected_file()

    def open_selected_file(self):
        path = self._selected_path()
        if not path:
            print("[GUI] Select a file in the list first.")
            return
        _open_path(path)  # opened only by the user, never by the script

    # ------------------------------ tray ------------------------------
    def hide_to_tray(self):
        if self.tray is None:
            try:
                menu = pystray.Menu(
                    pystray.MenuItem("Show Window", self._tray_show_cb, default=True),
                    pystray.MenuItem("Exit App", self._tray_exit_cb),
                )
                self.tray = pystray.Icon("WhatsAppArchiver", _make_tray_image(), APP_TITLE, menu)
                self.tray.run_detached()
            except Exception as e:
                self.tray = None
                print(f"[GUI][ERROR] Could not create the system tray icon: {e}")
                return
        self._flush_geometry()
        self.withdraw()
        print("[GUI] Window hidden to the system tray. The script keeps running in the background.")

    def _tray_show_cb(self, icon=None, item=None):
        self.ui_queue.put(("tray_show", None))

    def _tray_exit_cb(self, icon=None, item=None):
        self.ui_queue.put(("tray_exit", None))

    def _stop_tray_icon(self):
        if self.tray is not None:
            try:
                self.tray.stop()
            except Exception:
                pass
            self.tray = None

    def show_window(self):
        self._stop_tray_icon()
        self.deiconify()
        self.lift()
        self.focus_force()

    # ------------------------------ closing ------------------------------
    def _on_close_clicked(self):
        if self.settings["minimize_to_tray_on_close"]:
            self.hide_to_tray()
        else:
            self.exit_app()

    def exit_app(self):
        if self._closing:
            return
        self._closing = True
        self._flush_geometry()
        self.withdraw()
        try:
            if self._geo_job is not None:
                self.after_cancel(self._geo_job)
        except Exception:
            pass

        thread = self.bot_thread
        if thread is not None and thread.is_alive():
            self.stop_event.set()
            thread.join(timeout=8)
            if thread.is_alive():
                _quit_driver()
                thread.join(timeout=3)

        save_settings(self.settings)
        self._stop_tray_icon()
        sys.stdout, sys.stderr = self._orig_stdout, self._orig_stderr
        self.destroy()


def main():
    _install_hooks()
    ctk.set_appearance_mode("dark")
    ctk.set_default_color_theme("blue")
    app = ArchiverApp()
    app.mainloop()


if __name__ == "__main__":
    main()
