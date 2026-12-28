#!/usr/bin/env python
# -*- coding: utf-8 -*-
"""
Spatial 2-back (position-only) cognitive-fatigue induction task
===================================================================
Run in PsychoPy Coder (green "Run" arrow / F5).  Behavioural + self-report
data only.

PHASES
  Phase 0  setup: dialog, seed, window, refresh-rate measurement, instructions
  Phase 1  practice (feedback, accuracy criterion, repeatable) -> separate file
  Phase 2  main task: 4 time-based blocks of 20-trial mini-blocks
  Phase 3  inter-block interval (nominal 20 s) with 3 VAS (mouse)
  Phase 4  end screen, summary, safe close

TRIAL TYPES (mutually exclusive, exhaustive; checked in this priority)
  target  : pos[i] == pos[i-2]
  lure_1  : pos[i] == pos[i-1] and pos[i] != pos[i-2]
  lure_3  : pos[i] == pos[i-3] and pos[i] != pos[i-1] and pos[i] != pos[i-2]
  neither : pos[i] differs from pos[i-1], pos[i-2] and pos[i-3]

OUTPUT FILES (delimiter ';', one folder: OUTPUT_DIR)
  *_main_trials.csv      every main-task trial, raw, nothing removed
  *_practice_trials.csv  practice trials (never mixed with main data)
  *_vas.csv              VAS ratings per interval
  *_events.csv           event log (BLOCK_START, PAUSE, RESUME, EXIT, ...)
  *_summary.csv          one-row session summary
Rows are written and flushed to disk trial by trial, so an Esc / crash
never destroys earlier data.
"""

import os
import re
import sys
import csv
import math
import random
import hashlib
import datetime
import traceback
from collections import Counter

# =====================================================================
# CONFIGURATION  (everything you may want to edit is in this section)
# =====================================================================
# ---- Timing ---------------------------------------------------------
N_BLOCKS =  10
BLOCK_DURATION = 300
# s, NOMINAL active time per block (pauses excluded). Informational:
                               # the real length is set by N_MINIS_PER_BLOCK (see below)
BLOCK_END_TOLERANCE = 0.0      # s. A new mini-block starts only if it fits in
                               # BLOCK_DURATION + this tolerance (0 = never overshoot)
N_MINIS_PER_BLOCK = 10        # exact number of mini-blocks per main block (200 trials + 2 warm-up, fixed)
                               # 10 x 20 trials x (0.5 + ~1.0 s) = ~300 s  (+ ~3 s warm-up)
STIM_DURATION = 0.500          # s
ISI_MIN = 0.900                # s  (ISI ~ Uniform(ISI_MIN, ISI_MAX), then
ISI_MAX = 1.100                # s   rounded to whole frames)
PRE_BLOCK_FIXATION = 1.5       # s  grid + '+' before first trial of each block
INTERVAL_DURATION = 20.0       # s  nominal inter-block interval (extended if VAS is slower)

# ---- Trial-type proportions (must sum to exactly 1.0) -----------------
TARGET_PCT = 0.40
LURE1_PCT = 0.10
LURE3_PCT = 0.10
NEITHER_PCT = 0.40
MINI_BLOCK_SIZE = 20           # -> 8 / 2 / 2 / 8

# ---- Sequence constraints / generator ---------------------------------
MAX_TARGET_RUN = 3             # max consecutive targets (also across mini-blocks)
MAX_NONTARGET_RUN = 6          # max consecutive non-targets (lure_1/lure_3/neither)
STRICT_TARGETS = True          # generator-only: targets must not ALSO equal lag-1
                               # or lag-3 (avoids A A A / A A x A artefacts).
                               # classify_trial() itself follows the plain definitions.
MAX_SEQUENCE_ATTEMPTS = 10000  # per mini-block; then SequenceGenerationError
CANDIDATES_PER_MINIBLOCK = 25  # valid candidates generated; best position-balance wins
BALANCE_STRENGTH = 2.0         # >0: prefers rarely used positions for free choices
PREFLIGHT_SEEDS = 20           # quick generator self-check before the window opens

# ---- Keys -------------------------------------------------------------
RESPONSE_KEY = 'space'         # MATCH
PAUSE_KEY = 'p'
RESUME_KEY = 'p'               # e.g. 'return' also possible
EXIT_KEY = 'escape'
CONTINUE_KEY = 'return'

# ---- Practice ---------------------------------------------------------
PRACTICE_MINI_BLOCKS = 1       # 5 x 20 trials + 2 warm-up (~2.5-3 min with feedback)
PRACTICE_CRITERION = 0.70      # proportion correct (non-warm-up trials)
MAX_PRACTICE_REPEATS = 2       # repeats allowed after the first run
PRACTICE_FEEDBACK_DURATION = 0.6   # s, shown after the trial (practice only)
PRACTICE_SLOW_STIM_DURATION = 1.000  # s, stimulus time in the FIRST practice run (slow);
                                     # the SECOND practice run uses STIM_DURATION + ISI_MIN/MAX (= main task)

# ---- VAS ---------------------------------------------------------------
VAS_BEFORE_FIRST_BLOCK = True # baseline VAS before block 1 (recommended for analysis)
VAS_AFTER_LAST_BLOCK = True   # VAS after block 4 (spec: only BETWEEN blocks)
VAS_LOW_ON_LEFT = True         # False -> 0 on the right end of the line

# ---- Counter-balancing / seed -----------------------------------------
ODD_PARTICIPANT_SESSION1 = 'active'   # odd IDs: S1=active, S2=sham; even IDs: reverse
SEED_SALT = 'thesis-spatial-2back-v1' # change only before data collection starts

# ---- Display ------------------------------------------------------------
FULLSCREEN = True              # recommended for timing; False for debugging
WIN_SIZE = (1024, 768)
GRID_SPACING = 200             # px (auto-shrunk on small screens)
STIM_RADIUS = 30
FONT = 'Arial'                 # must contain Persian glyphs (Arial/Tahoma/Vazirmatn)
OUTPUT_DIR = 'data'

# ---- Optional add-ons present in the OLD script (OFF: not in the new spec)
USE_SERIAL_SUBTRACTION = False # 20-s serial-7s at the start of each block
SUBTRACTION_DURATION = 20
SUBTRACTION_STEP = 7
SUBTRACTION_MIN_START = 300
SUBTRACTION_MAX_START = 999
USE_DISTRACTOR = False         # random beep during ISI
DISTRACTOR_MIN = 15
DISTRACTOR_MAX = 30
DISTRACTOR_FREQ = 440
DISTRACTOR_DURATION = 0.15
# =====================================================================
# END OF CONFIGURATION
# =====================================================================

POSITIONS = tuple(range(1, 10))            # 1 2 3 / 4 5 6 / 7 8 9
TYPES = ('target', 'lure_1', 'lure_3', 'neither')
N_WARMUP = 2


class SequenceGenerationError(RuntimeError):
    pass


class EmergencyExit(Exception):
    pass


# =====================================================================
# CONFIG VALIDATION
# =====================================================================
def mini_block_counts():
    pcts = {'target': TARGET_PCT, 'lure_1': LURE1_PCT,
            'lure_3': LURE3_PCT, 'neither': NEITHER_PCT}
    counts = {}
    for k, v in pcts.items():
        x = v * MINI_BLOCK_SIZE
        if abs(x - round(x)) > 1e-9:
            raise ValueError("CONFIG ERROR: %s_PCT * MINI_BLOCK_SIZE = %.4f is not an "
                             "integer, so an exact mini-block distribution is impossible."
                             % (k, x))
        counts[k] = int(round(x))
    return counts


def validate_config():
    total = TARGET_PCT + LURE1_PCT + LURE3_PCT + NEITHER_PCT
    # float-safe version of "== 1.0"
    if abs(total - 1.0) > 1e-9:
        raise ValueError("CONFIG ERROR: TARGET_PCT + LURE1_PCT + LURE3_PCT + NEITHER_PCT "
                         "= %.6f, must be exactly 1.0" % total)
    counts = mini_block_counts()
    if sum(counts.values()) != MINI_BLOCK_SIZE:
        raise ValueError("CONFIG ERROR: counts %s do not sum to MINI_BLOCK_SIZE" % counts)
    if ISI_MIN > ISI_MAX or STIM_DURATION <= 0:
        raise ValueError("CONFIG ERROR: bad STIM_DURATION / ISI range")
    return counts


# =====================================================================
# SEQUENCE GENERATOR  (pure Python; no PsychoPy needed)
# =====================================================================
def get_lags(seq, i):
    """(pos[i-1], pos[i-2], pos[i-3]); None where the lag does not exist."""
    def g(k):
        return seq[i - k] if i - k >= 0 else None
    return g(1), g(2), g(3)


def classify_trial(current, lag1, lag2, lag3):
    """Actual trial type, computed ONLY from positions (never from intent)."""
    m1 = lag1 is not None and current == lag1
    m2 = lag2 is not None and current == lag2
    m3 = lag3 is not None and current == lag3
    flags = {
        'target': m2,
        'lure_1': m1 and not m2,
        'lure_3': m3 and not m1 and not m2,
        'neither': (not m1) and (not m2) and (not m3),
    }
    hits = [k for k, v in flags.items() if v]
    if len(hits) != 1:      # cannot happen; guards the mutual-exclusivity claim
        raise AssertionError("classification not exclusive: %s" % flags)
    return hits[0]


def annotate(positions, start, end=None):
    """Per-trial lag info + actual type for trial indices start..end-1."""
    end = len(positions) if end is None else end
    out = []
    for i in range(start, end):
        l1, l2, l3 = get_lags(positions, i)
        cur = positions[i]
        out.append({
            'index': i, 'position': cur,
            'lag1_pos': l1, 'lag2_pos': l2, 'lag3_pos': l3,
            'lag1_match': None if l1 is None else (cur == l1),
            'lag2_match': None if l2 is None else (cur == l2),
            'lag3_match': None if l3 is None else (cur == l3),
            'actual_type': classify_trial(cur, l1, l2, l3),
        })
    return out


def candidate_positions(ttype, lag1, lag2, lag3):
    """Positions that would realise `ttype` given the previous positions."""
    if ttype == 'target':
        if lag2 is None:
            return []
        c = lag2
        if STRICT_TARGETS and (c == lag1 or (lag3 is not None and c == lag3)):
            return []
        return [c]
    if ttype == 'lure_1':
        if lag1 is None or lag1 == lag2:
            return []
        return [lag1]
    if ttype == 'lure_3':
        if lag3 is None or lag3 == lag1 or lag3 == lag2:
            return []
        return [lag3]
    return [p for p in POSITIONS if p not in (lag1, lag2, lag3)]   # neither


def check_mini_block(prev_positions, t_run, n_run, built, counts):
    """Independent validation of one candidate mini-block (list of errors)."""
    errors = []
    positions = list(prev_positions) + [b['position'] for b in built]
    start = len(prev_positions)
    ann = annotate(positions, start)
    got = Counter()
    for b, a in zip(built, ann):
        if a['actual_type'] != b['intended_type']:
            errors.append("trial %d intended=%s actual=%s"
                          % (a['index'], b['intended_type'], a['actual_type']))
        got[a['actual_type']] += 1
        if a['actual_type'] == 'target':
            t_run += 1
            n_run = 0
        else:
            n_run += 1
            t_run = 0
        if t_run > MAX_TARGET_RUN:
            errors.append("target run > %d at trial %d" % (MAX_TARGET_RUN, a['index']))
        if n_run > MAX_NONTARGET_RUN:
            errors.append("non-target run > %d at trial %d" % (MAX_NONTARGET_RUN, a['index']))
    for k in TYPES:
        if got[k] != counts[k]:
            errors.append("count %s = %d, expected %d" % (k, got[k], counts[k]))
    if len(built) != MINI_BLOCK_SIZE:
        errors.append("mini-block length %d" % len(built))
    return errors


class BlockSequence:
    """Sequence of one block: 2 warm-up trials + successive 20-trial mini-blocks.
    Fully determined by (seed, stream); run-length limits and the lag
    context carry over across mini-block boundaries."""

    def __init__(self, seed, stream):
        self.seed = seed
        self.stream = stream
        self.rng = random.Random("%s|%s|positions" % (seed, stream))
        self.isi_rng = random.Random("%s|%s|isi" % (seed, stream))
        self.counts = mini_block_counts()
        p0 = self.rng.choice(POSITIONS)
        p1 = self.rng.choice([p for p in POSITIONS if p != p0])
        self.positions = [p0, p1]
        self.types = ['warmup', 'warmup']          # actual types (committed)
        self.t_run = 0
        self.n_run = 0
        self.pos_counts = Counter(self.positions)
        self.n_minis = 0
        self._queue = []
        self.stats = {'attempts': 0, 'dead_ends': 0, 'validation_rejections': 0,
                      'boundary_rejections': 0}
        self.max_attempts_used = 0

    def _isi(self):
        return self.isi_rng.uniform(ISI_MIN, ISI_MAX)

    def warmup_trials(self):
        return [{'position': p, 'intended_type': 'warmup', 'actual_type': 'warmup',
                 'lag1_pos': None, 'lag2_pos': None, 'lag3_pos': None,
                 'lag1_match': None, 'lag2_match': None, 'lag3_match': None,
                 'isi': self._isi(), 'is_warmup': True}
                for p in self.positions[:N_WARMUP]]

    def _try_build(self, state=None):
        if state is None:
            state = (self.positions, self.t_run, self.n_run, self.pos_counts)
        seq = list(state[0])
        t_run, n_run = state[1], state[2]
        pc = Counter(state[3])
        remaining = dict(self.counts)
        built = []
        for _ in range(MINI_BLOCK_SIZE):
            i = len(seq)
            l1, l2, l3 = get_lags(seq, i)
            options = []
            for t in TYPES:
                if remaining[t] <= 0:
                    continue
                if t == 'target' and t_run + 1 > MAX_TARGET_RUN:
                    continue
                if t != 'target' and n_run + 1 > MAX_NONTARGET_RUN:
                    continue
                cands = candidate_positions(t, l1, l2, l3)
                if cands:
                    options.append((t, cands))
            if not options:
                return None                                  # dead end
            t, cands = self.rng.choices(options, weights=[remaining[o[0]] for o in options])[0]
            lo = min(pc[c] for c in cands)
            w = [math.exp(-BALANCE_STRENGTH * (pc[c] - lo)) for c in cands]
            p = self.rng.choices(cands, weights=w)[0]
            built.append({'position': p, 'intended_type': t})
            seq.append(p)
            pc[p] += 1
            remaining[t] -= 1
            if t == 'target':
                t_run += 1
                n_run = 0
            else:
                n_run += 1
                t_run = 0
        return built

    def _balance_score(self, built):
        pc = Counter(self.pos_counts)
        for b in built:
            pc[b['position']] += 1
        vals = [pc[p] for p in POSITIONS]
        mean = sum(vals) / 9.0
        return sum((v - mean) ** 2 for v in vals)

    def _end_state(self, built):
        seq = self.positions + [b['position'] for b in built]
        pc = Counter(self.pos_counts)
        t_run, n_run = self.t_run, self.n_run
        for b, a in zip(built, annotate(seq, len(self.positions))):
            pc[a['position']] += 1
            if a['actual_type'] == 'target':
                t_run += 1
                n_run = 0
            else:
                n_run += 1
                t_run = 0
        return (seq, t_run, n_run, pc)

    def _extendable(self, built, probes=40):
        """Dead-end guard across the mini-block boundary: a candidate is only
        accepted if a valid FOLLOWING mini-block can still be built from its
        end state (e.g. a block that ends 'lure_1 after 5 non-targets' would
        make a legal continuation impossible)."""
        state = self._end_state(built)
        for _ in range(probes):
            nxt = self._try_build(state)
            if nxt is not None and not check_mini_block(state[0], state[1], state[2],
                                                        nxt, self.counts):
                return True
        return False

    def pregenerate(self, n):
        """Build n mini-blocks BEFORE the block starts, so no computation happens
        between trials (keeps frame timing clean). Same sequence as lazy generation."""
        while len(self._queue) < n:
            self._queue.append(self._generate_mini_block())

    def next_mini_block(self):
        if self._queue:
            return self._queue.pop(0)
        return self._generate_mini_block()

    def _generate_mini_block(self):
        """Generate, validate and COMMIT the next 20-trial mini-block."""
        cands = []
        used = 0
        best = None
        while best is None and used < MAX_SEQUENCE_ATTEMPTS:
            while len(cands) < CANDIDATES_PER_MINIBLOCK and used < MAX_SEQUENCE_ATTEMPTS:
                used += 1
                self.stats['attempts'] += 1
                built = self._try_build()
                if built is None:
                    self.stats['dead_ends'] += 1
                    continue
                errs = check_mini_block(self.positions, self.t_run, self.n_run,
                                        built, self.counts)
                if errs:
                    self.stats['validation_rejections'] += 1
                    continue
                cands.append(built)
            cands.sort(key=lambda c: (self._balance_score(c), self.rng.random()))
            while cands and best is None:
                c = cands.pop(0)
                if self._extendable(c):
                    best = c
                else:
                    self.stats['boundary_rejections'] += 1
            if not cands and best is None and used >= MAX_SEQUENCE_ATTEMPTS:
                break
        self.max_attempts_used = max(self.max_attempts_used, used)
        if best is None:
            raise SequenceGenerationError(
                "No valid mini-block after %d attempts (seed=%s, stream=%s, mini-block %d). "
                "Constraints are probably infeasible: check *_PCT, MAX_TARGET_RUN, "
                "MAX_NONTARGET_RUN, MINI_BLOCK_SIZE."
                % (MAX_SEQUENCE_ATTEMPTS, self.seed, self.stream, self.n_minis + 1))
        start = len(self.positions)
        positions = self.positions + [b['position'] for b in best]
        ann = annotate(positions, start)
        trials = []
        for b, a in zip(best, ann):
            t = dict(a)
            t['intended_type'] = b['intended_type']
            t['isi'] = self._isi()
            t['is_warmup'] = False
            trials.append(t)
            self.positions.append(a['position'])
            self.types.append(a['actual_type'])
            self.pos_counts[a['position']] += 1
            if a['actual_type'] == 'target':
                self.t_run += 1
                self.n_run = 0
            else:
                self.n_run += 1
                self.t_run = 0
        self.n_minis += 1
        return trials


def preflight_sequence_check(n_seeds=PREFLIGHT_SEEDS):
    """Fast sanity check before the window opens (full test: test_sequence_generator.py)."""
    counts = validate_config()
    for s in range(n_seeds):
        for b in (1, 2):
            seq = BlockSequence(10000 + s, "preflight_b%d" % b)
            for _ in range(3):
                mini = seq.next_mini_block()
                c = Counter(t['actual_type'] for t in mini)
                if any(c[k] != counts[k] for k in TYPES):
                    raise SequenceGenerationError("preflight: wrong mini-block counts %s" % c)
    return True


# =====================================================================
# CONDITION / SEED
# =====================================================================
def get_condition(participant, session, override='auto'):
    if override in ('active', 'sham'):
        return override
    digits = re.findall(r'\d+', str(participant))
    if not digits:
        raise ValueError("Participant ID has no digits: choose condition manually in the dialog.")
    odd = int(digits[-1]) % 2 == 1
    first = ODD_PARTICIPANT_SESSION1 if odd else ('sham' if ODD_PARTICIPANT_SESSION1 == 'active' else 'active')
    other = 'sham' if first == 'active' else 'active'
    return first if int(session) == 1 else other


def derive_seed(participant, session):
    h = hashlib.sha256(("%s|%s|%s" % (SEED_SALT, participant, session)).encode('utf-8')).hexdigest()
    return int(h[:8], 16)


# =====================================================================
# DATA FILES
# =====================================================================
TRIAL_COLUMNS = [
    'participant', 'session', 'condition', 'phase', 'block', 'mini_block', 'trial',
    'trial_in_miniblock', 'trial_global', 'is_warmup', 'trial_status', 'post_pause_flag',
    'stim_onset_time', 'stim_onset_clock', 'seed', 'position', 'position_match',
    'lag1_pos', 'lag2_pos', 'lag3_pos', 'lag1_match', 'lag2_match', 'lag3_match',
    'intended_trial_type', 'actual_trial_type', 'key_mapping',
    'key', 'other_keys', 'extra_presses', 'response', 'correct_response', 'RT',
    'correct', 'omission', 'outcome',
    'refresh_rate', 'stim_frames', 'isi_frames', 'isi_planned_ms',
    'stim_dur_planned_ms', 'stim_dur_actual_ms', 'isi_actual_ms',
    'dropped_frames', 'max_frame_interval_ms',
    'distractor_played', 'pause_count', 'pause_duration', 'emergency_exit']
EVENT_COLUMNS = ['clock_s', 'wall_time', 'participant', 'session', 'phase', 'block',
                 'trial_global', 'event', 'details']
VAS_COLUMNS = ['participant', 'session', 'condition', 'seed', 'after_block', 'onset_clock_s',
               'VAS_fatigue', 'VAS_sleepiness', 'VAS_motivation',
               'VAS_fatigue_RT', 'VAS_sleepiness_RT', 'VAS_motivation_RT',
               'VAS_fatigue_RT_confirm', 'VAS_sleepiness_RT_confirm', 'VAS_motivation_RT_confirm',
               'interval_actual_s', 'interval_nominal_s', 'interval_extended']


def _fmt(v):
    if v is None:
        return 'NA'
    if isinstance(v, float):
        return repr(round(v, 6))
    return v


class CsvLog:
    """Row-by-row ';' CSV, flushed + fsync'd after every row (crash/Esc safe)."""

    def __init__(self, path, columns):
        self.path = path
        self.columns = columns
        self.f = open(path, 'w', newline='', encoding='utf-8')
        self.w = csv.DictWriter(self.f, fieldnames=columns, delimiter=';',
                                extrasaction='ignore', restval='NA')
        self.w.writeheader()
        self._sync()

    def _sync(self):
        self.f.flush()
        try:
            os.fsync(self.f.fileno())
        except OSError:
            pass

    def write(self, row):
        if self.f.closed:
            return
        self.w.writerow({k: _fmt(v) for k, v in row.items()})
        self.f.flush()      # fast; survives Esc / Python crash. fsync only at safe moments

    def sync(self):
        if not self.f.closed:
            self._sync()

    def close(self):
        if not self.f.closed:
            self._sync()
            self.f.close()


# =====================================================================
# PERSIAN TEXT
# =====================================================================
TEXT = {
    'intro1': (
        "به این آزمون خوش آمدید\n\n"
        "در هر مرحله یک دایره‌ی سفید در یکی از 9 خانه‌ی شبکه ظاهر می‌شود.\n"
        "موقعیت دایره‌ی فعلی را با موقعیت دایره‌ی دو مرحله قبل مقایسه کنید.\n\n"
        "اگر موقعیت‌ها یکسان بود، کلید Space را بزنید.\n"
        "اگر یکسان نبود، هیچ کلیدی نزنید.\n\n"
        "فقط مقایسه با دو مرحله قبل ملاک است؛\n"
        "تکرار موقعیتِ مرحله‌ی قبلی نیازی به پاسخ ندارد.\n\n"
        "سرعت و دقت هر دو مهم هستند.\n"
        "بین دایره‌ها علامت + نمایش داده می‌شود؛ در این فاصله نیز می‌توانید پاسخ دهید.\n\n"
        "برای ادامه کلید Enter را بزنید"),
    'intro2_title': "مثال",
    'intro2_ex1': "مثال 1: مرحله‌ی 3 با مرحله‌ی 1 یکسان است: کلید Space",
    'intro2_ex2': "مثال 2: مرحله‌ی 3 با مرحله‌ی 1 متفاوت است: هیچ کلیدی نزنید",
    'step': "مرحله‌ی %d",
    'intro2_foot': "برای ادامه کلید Enter را بزنید",
    'practice_skip': "فاز تمرین رد شد.\n\nبلوک‌های اصلی شروع می‌شوند.\nبرای ادامه کلید Enter را بزنید",
    'practice_start': "تمرین\n\nدر تمرین بعد از هر مرحله بازخورد می‌بینید.\n\nبرای شروع تمرین کلید Enter را بزنید",
    'practice_start_slow': "تمرین اول\n\nدر این تمرین دایره‌ها آهسته‌تر نمایش داده می‌شوند.\nبعد از هر مرحله بازخورد می‌بینید.\n\nبرای شروع تمرین کلید Enter را بزنید",
    'practice_start_main': "تمرین دوم\n\nاین بار سرعت نمایش دایره‌ها دقیقاً مثل آزمون اصلی است.\nبعد از هر مرحله هنوز بازخورد می‌بینید.\n\nبرای شروع تمرین کلید Enter را بزنید",
    'practice_pass_slow': "تمرین اول تمام شد.\nدقت شما: %d٪\n\nدر تمرین بعدی سرعت نمایش دایره‌ها بیشتر است و دقیقاً مثل آزمون اصلی خواهد بود.\nبرای ادامه کلید Enter را بزنید",
    'fb_correct': "درست",
    'fb_wrong': "نادرست",
    'fb_slow': "خیلی کند / پاسخی ثبت نشد",
    'practice_pass': "تمرین تمام شد.\nدقت شما: %d٪\n\nاز این پس بازخوردی نمایش داده نمی‌شود.\nبرای ادامه کلید Enter را بزنید",
    'practice_repeat': "دقت شما: %d٪\nتمرین را یک بار دیگر تکرار می‌کنیم.\n\nبرای ادامه کلید Enter را بزنید",
    'practice_giveup': "تمرین تمام شد.\nلطفاً به آزمایشگر اطلاع دهید.\n\nبرای ادامه کلید Enter را بزنید",
    'main_start': "آزمون اصلی\n\nدر این بخش بازخوردی نمایش داده نمی‌شود.\nبرای شروع کلید Enter را بزنید",
    'pause': "آزمون متوقف شد\n\nبرای ادامه کلید %s را بزنید",
    'block_start': "بلوک %d از %d\n\nبرای شروع کلید Enter را بزنید",
    'vas_confirm': "تأیید",
    'vas_hint': "روی خط کلیک کنید؛ می‌توانید قبل از تأیید آن را اصلاح کنید",
    'rest': "لطفاً استراحت کنید\n\nزمان باقی‌مانده: %d ثانیه",
    'next_block': "برای شروع بلوک بعدی کلید Enter را بزنید",
    'end': "آزمون به پایان رسید\n\nاز همکاری شما سپاسگزاریم",
    'sub_instr': "از عدد %d شروع کنید و پشت سر هم %d تا کم کنید.\nهر جواب را تایپ کرده و Enter بزنید.",
}
VAS_ITEMS = [
    ('fatigue', "در حال حاضر چقدر احساس خستگی ذهنی می‌کنید؟",
     "اصلاً خسته نیستم", "بسیار خسته‌ام"),
    ('sleepiness', "در حال حاضر چقدر احساس خواب‌آلودگی می‌کنید؟",
     "کاملاً هوشیارم", "بسیار خواب‌آلودم"),
    ('motivation', "در حال حاضر چقدر برای ادامه‌ی آزمون انگیزه دارید؟",
     "اصلاً انگیزه ندارم", "انگیزه‌ی زیاد دارم"),
]

# PsychoPy modules are imported lazily (so the generator can be tested without PsychoPy)
visual = core = event = gui = keyboard = sound = None
fix_persian = None


def _load_psychopy():
    global visual, core, event, gui, keyboard, sound, fix_persian
    from psychopy import visual as _v, core as _c, event as _e, gui as _g
    from psychopy.hardware import keyboard as _k
    visual, core, event, gui, keyboard = _v, _c, _e, _g, _k
    if USE_DISTRACTOR:
        from psychopy import sound as _s
        sound = _s
    try:
        import arabic_reshaper
        from bidi.algorithm import get_display

        def _fix(text):
            # line by line, so multi-line paragraphs keep the right order
            return "\n".join(get_display(arabic_reshaper.reshape(l)) for l in text.split("\n"))
        fix_persian = _fix
    except ImportError:
        print("WARNING: arabic_reshaper / python-bidi missing -> Persian will look broken. "
              "pip install arabic-reshaper python-bidi")
        fix_persian = lambda t: t


# =====================================================================
# EXPERIMENT
# =====================================================================
class Experiment:
    def __init__(self, info):
        self.participant = str(info['participant']).strip()
        self.session = int(info['session'])
        self.condition = get_condition(self.participant, self.session,
                                       info.get('condition', 'auto'))
        so = str(info.get('seed_override', '')).strip()
        self.seed = int(so) if so else derive_seed(self.participant, self.session)
        self.phase = 'phase0_setup'
        self.fps = None
        self.emergency = False
        self.pause_count = 0
        self.pause_total = 0.0
        self.block_paused = 0.0
        self.post_pause_remaining = 0
        self.trial_global = 0
        self.last_trial = {}
        self.cur_block = 0
        self.skip_practice = bool(info.get('skip_practice', False))
        self.practice_info = {'runs': 0, 'last_accuracy': None, 'criterion_met': None,
                              'skipped': self.skip_practice}
        self.block_summaries = []
        self.logs_open = False
        self.win = None
        self.next_distractor = None

    # ---------------- logging ----------------
    def log_event(self, name, details=''):
        if not self.logs_open:
            return
        self.event_log.write({
            'clock_s': round(self.clock.getTime(), 4),
            'wall_time': datetime.datetime.now().strftime('%Y-%m-%d %H:%M:%S.%f')[:-3],
            'participant': self.participant, 'session': self.session,
            'phase': self.phase, 'block': self.cur_block,
            'trial_global': self.trial_global, 'event': name, 'details': details})

    # ---------------- setup ----------------
    def setup(self):
        os.makedirs(OUTPUT_DIR, exist_ok=True)
        stamp = datetime.datetime.now().strftime('%Y%m%d_%H%M%S')
        base = os.path.join(OUTPUT_DIR, "%s_S%d_%s" % (self.participant, self.session, stamp))
        self.main_log = CsvLog(base + '_main_trials.csv', TRIAL_COLUMNS)
        self.practice_log = CsvLog(base + '_practice_trials.csv', TRIAL_COLUMNS)
        self.event_log = CsvLog(base + '_events.csv', EVENT_COLUMNS)
        self.vas_log = CsvLog(base + '_vas.csv', VAS_COLUMNS)
        self.summary_path = base + '_summary.csv'
        self.logs_open = True

        self.clock = core.Clock()
        self.win = visual.Window(size=WIN_SIZE, fullscr=FULLSCREEN, units='pix',
                                 color='grey', allowGUI=False, waitBlanking=True)
        self.win.mouseVisible = False
        self.kb = keyboard.Keyboard()
        self.mouse = event.Mouse(win=self.win, visible=False)

        W, H = self.win.size
        self.W, self.H = W, H
        sp = int(min(GRID_SPACING, H / 3.6))
        self.spacing = sp
        self.grid_xy = {}
        for p in POSITIONS:
            r, c = (p - 1) // 3, (p - 1) % 3
            self.grid_xy[p] = ((c - 1) * sp, (1 - r) * sp)      # 1 = top-left ... 9 = bottom-right
        self.cells = [visual.Rect(self.win, width=sp * 0.9, height=sp * 0.9, pos=self.grid_xy[p],
                                  lineColor='white', fillColor=None, lineWidth=2) for p in POSITIONS]
        self.stim = visual.Circle(self.win, radius=STIM_RADIUS, fillColor='white', lineColor='white')
        self.fixation = visual.TextStim(self.win, text='+', color='white', height=70, font=FONT)
        wrap = min(W * 0.92, 980)
        self.msg = visual.TextStim(self.win, text='', color='white', height=26, wrapWidth=wrap,
                                   font=FONT, alignText='center')
        self.small = visual.TextStim(self.win, text='', color='white', height=22, wrapWidth=wrap,
                                     font=FONT, alignText='center')
        self.fb = visual.TextStim(self.win, text='', height=40, wrapWidth=wrap, font=FONT)
        self.input_text = visual.TextStim(self.win, text='', color='white', height=40, font=FONT)
        self.mini_rect = visual.Rect(self.win, width=24, height=24, lineColor='white',
                                     fillColor=None, lineWidth=1)
        self.mini_dot = visual.Circle(self.win, radius=15, fillColor='white', lineColor='white')
        self.beep = (sound.Sound(value=DISTRACTOR_FREQ, secs=DISTRACTOR_DURATION)
                     if USE_DISTRACTOR else None)

        self.log_event('SESSION_START',
                       'seed=%s condition=%s fullscreen=%s' % (self.seed, self.condition, FULLSCREEN))
        # ---- refresh rate (measured, not assumed) ----
        fps = self.win.getActualFrameRate(nIdentical=10, nMaxFrames=200, nWarmUpFrames=20,
                                          threshold=1)
        if not fps:
            fps = 60.0
            print("WARNING: could not measure refresh rate; assuming 60 Hz")
            self.log_event('REFRESH_WARNING', 'measurement failed, assumed 60 Hz')
        self.fps = float(fps)
        self.frame_dur = 1.0 / self.fps
        self.stim_frames = max(1, int(round(STIM_DURATION * self.fps)))
        est = (N_MINIS_PER_BLOCK * MINI_BLOCK_SIZE + N_WARMUP) * (self.stim_frames * self.frame_dur
                                                                 + (ISI_MIN + ISI_MAX) / 2.0)
        self.log_event('BLOCK_PLAN', 'expected active block length ~%.1f s (nominal BLOCK_DURATION=%s)'
                       % (est, BLOCK_DURATION))
        self.log_event('REFRESH', 'fps=%.4f frame_ms=%.4f stim_frames=%d (planned %.1f ms)'
                       % (self.fps, self.frame_dur * 1000, self.stim_frames,
                          self.stim_frames * self.frame_dur * 1000))

    def set_stim_duration(self, seconds):
        """Change stimulus duration (frame-counted). Used only to switch between the
        slow practice run and the main-task timing."""
        self.stim_frames = max(1, int(round(seconds * self.fps)))
        self.log_event('STIM_DURATION_SET', 'requested=%.3f s stim_frames=%d (planned %.1f ms)'
                       % (seconds, self.stim_frames, self.stim_frames * self.frame_dur * 1000))

    # ---------------- low-level helpers ----------------
    def _stamp(self, d, key):
        d[key] = self.clock.getTime()

    def _stamp_list(self, lst):
        lst.append(self.clock.getTime())

    def _check_exit(self, name):
        if name == EXIT_KEY:
            raise EmergencyExit()

    def draw_grid(self):
        for c in self.cells:
            c.draw()

    def flip_msg(self, text, small=False):
        t = self.small if small else self.msg
        t.text = fix_persian(text)
        t.draw()
        self.win.flip()

    def wait_for(self, keys, draw=None, text=None):
        """Frame-based wait for one of `keys`; Esc is always live."""
        self.kb.clearEvents()
        while True:
            if draw is not None:
                draw()
            elif text is not None:
                self.msg.text = fix_persian(text)
                self.msg.draw()
            self.win.flip()
            for k in self.kb.getKeys(waitRelease=False, clear=True):
                self._check_exit(k.name)
                if k.name in keys:
                    return k.name

    def show_for(self, seconds, draw):
        """Show `draw()` for `seconds` (frame-counted); Esc live."""
        n = max(1, int(round(seconds * self.fps)))
        for _ in range(n):
            draw()
            self.win.flip()
            for k in self.kb.getKeys(waitRelease=False, clear=True):
                self._check_exit(k.name)

    def draw_grid_fix(self):
        self.draw_grid()
        self.fixation.draw()

    def draw_mini_grid(self, cx, cy, pos, cell=26):
        for p in POSITIONS:
            r, c = (p - 1) // 3, (p - 1) % 3
            self.mini_rect.width = self.mini_rect.height = cell * 0.92
            self.mini_rect.pos = (cx + (c - 1) * cell, cy + (1 - r) * cell)
            self.mini_rect.draw()
        r, c = (pos - 1) // 3, (pos - 1) % 3
        self.mini_dot.radius = cell * 0.32
        self.mini_dot.pos = (cx + (c - 1) * cell, cy + (1 - r) * cell)
        self.mini_dot.draw()

    # ---------------- pause ----------------
    def do_pause(self):
        self.log_event('PAUSE', 'key=%s' % PAUSE_KEY)
        self.pause_count += 1
        t0 = self.clock.getTime()
        self.kb.getKeys(waitRelease=False, clear=True)
        self.kb.clearEvents()
        self.msg.text = fix_persian(TEXT['pause'] % RESUME_KEY.upper())
        resumed = False
        while not resumed:
            self.msg.draw()
            self.win.flip()
            for k in self.kb.getKeys(waitRelease=False, clear=True):
                self._check_exit(k.name)
                if k.name == RESUME_KEY:
                    resumed = True
        dur = self.clock.getTime() - t0
        self.pause_total += dur
        self.block_paused += dur           # paused time is NOT active task time
        self.post_pause_remaining = 2
        self.main_log.sync()
        self.log_event('RESUME', 'pause_duration_s=%.3f' % dur)
        self.show_for(PRE_BLOCK_FIXATION, self.draw_grid_fix)
        return dur

    # ---------------- one trial ----------------
    def run_trial(self, t, ctx):
        """Frame-based trial: stimulus (no fixation) -> ISI (fixation only here)."""
        n_stim = self.stim_frames
        n_isi = t['isi_frames']
        pos = t['position']
        self.stim.pos = self.grid_xy[pos]
        self.trial_global += 1
        trial_in_block = ctx['trial_in_block']
        onset = {}
        frame_times = []
        resp = []                    # (name, rt) in order
        status = 'ok'
        beep_played = False
        pause_hit = False
        flagged = self.post_pause_remaining > 0
        self.last_trial = {'phase': self.phase, 'block': ctx['block'], 'trial': trial_in_block,
                           'trial_global': self.trial_global, 'position': pos}
        try:
            for f in range(n_stim + n_isi):
                self.draw_grid()
                if f < n_stim:
                    self.stim.draw()
                else:
                    self.fixation.draw()
                if f == 0:
                    self.win.callOnFlip(self.kb.clock.reset)       # RT zero = real onset flip
                    self.win.callOnFlip(self._stamp, onset, 'stim')
                if f == n_stim:
                    self.win.callOnFlip(self._stamp, onset, 'isi')
                    if self.beep is not None and self.next_distractor is not None \
                            and ctx.get('block_clock') is not None \
                            and (ctx['block_clock'].getTime() - self.block_paused) >= self.next_distractor:
                        self.beep.play()
                        beep_played = True
                        self.next_distractor = (ctx['block_clock'].getTime() - self.block_paused
                                                + random.uniform(DISTRACTOR_MIN, DISTRACTOR_MAX))
                self.win.callOnFlip(self._stamp_list, frame_times)
                self.win.flip()
                for k in self.kb.getKeys(waitRelease=False, clear=True):
                    name, rt = k.name, k.rt
                    if name == EXIT_KEY:
                        raise EmergencyExit()
                    if name == PAUSE_KEY:
                        pause_hit = True
                        continue
                    if rt is not None and rt < 0:
                        # pressed during the last frame of the PREVIOUS trial
                        self.log_event('BOUNDARY_PRESS', 'key=%s rt=%.4f (belongs to previous trial)'
                                       % (name, rt))
                        continue
                    resp.append((name, rt))
                if pause_hit:
                    status = 'interrupted_pause'
                    self.do_pause()
                    break
        except EmergencyExit:
            self.emergency = True
            row = self._build_row(t, ctx, onset, frame_times, resp, 'emergency_exit', flagged, False)
            row['emergency_exit'] = True
            ctx['log'].write(row)
            raise

        row = self._build_row(t, ctx, onset, frame_times, resp, status, flagged, beep_played)
        ctx['log'].write(row)
        if self.post_pause_remaining > 0 and status == 'ok':
            self.post_pause_remaining -= 1
        self.last_trial['outcome'] = row['outcome']
        if ctx.get('feedback') and status == 'ok' and not t['is_warmup']:
            self._show_feedback(row['outcome'])
        return row

    def _show_feedback(self, outcome):
        if outcome in ('hit', 'correct_rejection'):
            self.fb.text, self.fb.color = fix_persian(TEXT['fb_correct']), 'lightgreen'
        elif outcome == 'false_alarm':
            self.fb.text, self.fb.color = fix_persian(TEXT['fb_wrong']), 'red'
        else:
            self.fb.text, self.fb.color = fix_persian(TEXT['fb_slow']), 'orange'

        def d():
            self.draw_grid()
            self.fb.pos = (0, 0)
            self.fb.draw()
        self.show_for(PRACTICE_FEEDBACK_DURATION, d)

    def _build_row(self, t, ctx, onset, frame_times, resp, status, flagged, beep_played):
        space = [rt for (n, rt) in resp if n == RESPONSE_KEY]
        others = [n for (n, rt) in resp if n != RESPONSE_KEY]
        responded = len(space) > 0
        rt = min(space) if responded else None
        is_warm = t['is_warmup']
        valid = (status == 'ok')
        if is_warm or not valid:
            correct = omission = None
            outcome = 'warmup' if is_warm and valid else status
            correct_resp = 'NA' if is_warm else ('MATCH' if t['actual_type'] == 'target' else 'NONMATCH')
        else:
            is_target = t['actual_type'] == 'target'
            correct = int(responded == is_target)
            omission = int(is_target and not responded)
            if is_target:
                outcome = 'hit' if responded else 'miss'
            else:
                outcome = 'false_alarm' if responded else 'correct_rejection'
            correct_resp = 'MATCH' if is_target else 'NONMATCH'
        # timing quality
        stim_act = isi_act = max_iv = None
        dropped = None
        if 'stim' in onset and 'isi' in onset:
            stim_act = (onset['isi'] - onset['stim']) * 1000
        if 'isi' in onset and frame_times:
            isi_act = (frame_times[-1] - onset['isi']) * 1000 + self.frame_dur * 1000
        if len(frame_times) > 1:
            iv = [b - a for a, b in zip(frame_times[:-1], frame_times[1:])]
            max_iv = max(iv) * 1000
            dropped = sum(1 for x in iv if x > 1.5 * self.frame_dur)
        onset_t = onset.get('stim')
        row = {
            'participant': self.participant, 'session': self.session,
            'condition': self.condition, 'phase': ctx['phase_label'],
            'block': ctx['block'], 'mini_block': ctx['mini_block'],
            'trial': ctx['trial_in_block'], 'trial_in_miniblock': ctx['trial_in_mini'],
            'trial_global': self.trial_global, 'is_warmup': is_warm,
            'trial_status': status, 'post_pause_flag': int(flagged or status != 'ok'),
            'stim_onset_time': onset_t,
            'stim_onset_clock': datetime.datetime.now().strftime('%H:%M:%S.%f')[:-3],
            'seed': self.seed, 'position': t['position'],
            'position_match': t['lag2_match'],
            'lag1_pos': t['lag1_pos'], 'lag2_pos': t['lag2_pos'], 'lag3_pos': t['lag3_pos'],
            'lag1_match': t['lag1_match'], 'lag2_match': t['lag2_match'],
            'lag3_match': t['lag3_match'],
            'intended_trial_type': t['intended_type'], 'actual_trial_type': t['actual_type'],
            'key_mapping': '%s=MATCH; no_key=NONMATCH' % RESPONSE_KEY,
            'key': RESPONSE_KEY if responded else None,
            'other_keys': ','.join(others) if others else None,
            'extra_presses': (len(space) - 1) if responded else 0,
            'response': ('MATCH' if responded else 'NONMATCH') if valid else None,
            'correct_response': correct_resp,
            'RT': (rt * 1000.0) if rt is not None else None,       # ms, raw, never filtered
            'correct': correct, 'omission': omission, 'outcome': outcome,
            'refresh_rate': round(self.fps, 4), 'stim_frames': self.stim_frames,
            'isi_frames': t['isi_frames'], 'isi_planned_ms': t['isi'] * 1000,
            'stim_dur_planned_ms': self.stim_frames * self.frame_dur * 1000,
            'stim_dur_actual_ms': stim_act, 'isi_actual_ms': isi_act,
            'dropped_frames': dropped, 'max_frame_interval_ms': max_iv,
            'distractor_played': beep_played if USE_DISTRACTOR else None,
            'pause_count': self.pause_count, 'pause_duration': round(self.pause_total, 4),
            'emergency_exit': False,
        }
        return row

    def plan(self, trials):
        for t in trials:
            t['isi_frames'] = max(1, int(round(t['isi'] * self.fps)))
        return sum(self.stim_frames + t['isi_frames'] for t in trials) / self.fps

    # ---------------- Phase 0 ----------------
    def phase0(self):
        self.phase = 'phase0_setup'
        self.wait_for([CONTINUE_KEY], text=TEXT['intro1'])
        # example screen
        def draw_ex():
            self.small.text = fix_persian(TEXT['intro2_title'])
            self.small.pos = (0, self.H * 0.40)
            self.small.draw()
            for row_i, (seq, cap) in enumerate([([2, 5, 2], 'intro2_ex1'), ([2, 5, 8], 'intro2_ex2')]):
                cy = self.H * 0.14 - row_i * self.H * 0.34
                for j, p in enumerate(seq):
                    cx = (j - 1) * 230
                    self.draw_mini_grid(cx, cy, p)
                    self.small.text = fix_persian(TEXT['step'] % (j + 1))
                    self.small.pos = (cx, cy - 62)
                    self.small.draw()
                self.small.text = fix_persian(TEXT[cap])
                self.small.pos = (0, cy - 105)
                self.small.draw()
            self.small.text = fix_persian(TEXT['intro2_foot'])
            self.small.pos = (0, -self.H * 0.45)
            self.small.draw()
            self.small.pos = (0, 0)
        self.wait_for([CONTINUE_KEY], draw=draw_ex)

    # ---------------- Phase 1 ----------------
    def phase1_practice(self):
        self.phase = 'phase1_practice'
        self.cur_block = 0
        # ---- skip_practice: jump straight to Phase 2 ----
        if self.skip_practice:
            self.log_event('PRACTICE_SKIPPED', 'skip_practice=True')
            self.wait_for([CONTINUE_KEY], text=TEXT['practice_skip'])
            return
        # Two practice runs: (1) slow stimulus, (2) exactly the main-task timing.
        # Each run keeps the original criterion / repeat logic.
        stages = [
            {'name': 'slow', 'label': 'phase1_practice_slow', 'stim': PRACTICE_SLOW_STIM_DURATION,
             'start': 'practice_start_slow', 'pass': 'practice_pass_slow'},
            {'name': 'main', 'label': 'phase1_practice_main', 'stim': STIM_DURATION,
             'start': 'practice_start_main', 'pass': 'practice_pass'},
        ]
        by_stage = []
        try:
            for si, st in enumerate(stages):
                self.set_stim_duration(st['stim'])
                rep = 0
                while True:
                    self.wait_for([CONTINUE_KEY], text=TEXT[st['start']])
                    self.practice_info['runs'] += 1
                    self.log_event('PRACTICE_START', 'stage=%s run=%d stim_frames=%d'
                                   % (st['name'], rep + 1, self.stim_frames))
                    acc = self._practice_round(si, rep, st['label'])
                    self.practice_info['last_accuracy'] = acc
                    self.log_event('PRACTICE_END', 'stage=%s run=%d accuracy=%.4f'
                                   % (st['name'], rep + 1, acc))
                    if acc >= PRACTICE_CRITERION:
                        self.practice_info['criterion_met'] = True
                        by_stage.append('%s=%.3f(met)' % (st['name'], acc))
                        self.wait_for([CONTINUE_KEY], text=TEXT[st['pass']] % round(acc * 100))
                        break
                    if rep >= MAX_PRACTICE_REPEATS:
                        self.practice_info['criterion_met'] = False
                        by_stage.append('%s=%.3f(not_met)' % (st['name'], acc))
                        self.log_event('PRACTICE_CRITERION_NOT_MET', 'stage=%s accuracy=%.4f'
                                       % (st['name'], acc))
                        print("NOTE: practice criterion not met (%s) after %d runs (accuracy %.2f)"
                              % (st['name'], rep + 1, acc))
                        self.wait_for([CONTINUE_KEY], text=TEXT['practice_giveup'])
                        break
                    self.wait_for([CONTINUE_KEY], text=TEXT['practice_repeat'] % round(acc * 100))
                    rep += 1
        finally:
            self.practice_info['by_stage'] = ';'.join(by_stage)
            self.set_stim_duration(STIM_DURATION)      # main task ALWAYS uses STIM_DURATION

    def _practice_round(self, stage, rep, label):
        seq = BlockSequence(self.seed, 'practice_s%d_r%d' % (stage, rep))
        seq.pregenerate(PRACTICE_MINI_BLOCKS)
        self.show_for(PRE_BLOCK_FIXATION, self.draw_grid_fix)
        ctx_base = {'phase_label': label, 'block': 0, 'log': self.practice_log,
                    'feedback': True, 'block_clock': None}
        n = 0
        correct = scored = 0
        warm = seq.warmup_trials()
        self.plan(warm)
        for t in warm:
            n += 1
            ctx = dict(ctx_base, mini_block=0, trial_in_block=n, trial_in_mini=n)
            self.run_trial(t, ctx)
        for m in range(1, PRACTICE_MINI_BLOCKS + 1):
            mini = seq.next_mini_block()
            self.plan(mini)
            for j, t in enumerate(mini, 1):
                n += 1
                ctx = dict(ctx_base, mini_block=m, trial_in_block=n, trial_in_mini=j)
                row = self.run_trial(t, ctx)
                if row['correct'] is not None:
                    scored += 1
                    correct += row['correct']
        return correct / scored if scored else 0.0

    # ---------------- Phase 2 / 3 ----------------
    def phase2_main(self):
        self.wait_for([CONTINUE_KEY], text=TEXT['main_start'])
        if VAS_BEFORE_FIRST_BLOCK:
            self.run_interval_vas(0)
            self.wait_for([CONTINUE_KEY], text=TEXT['next_block'])
        for b in range(1, N_BLOCKS + 1):
            self.run_main_block(b)
            last = (b == N_BLOCKS)
            if (not last) or VAS_AFTER_LAST_BLOCK:
                self.run_interval_vas(b)
            if not last:
                self.phase = 'phase3_interval'
                self.wait_for([CONTINUE_KEY], text=TEXT['next_block'])

    def run_main_block(self, b):
        self.phase = 'phase2_main'
        self.cur_block = b
        self.log_event('BLOCK_START', 'block=%d' % b)
        if USE_SERIAL_SUBTRACTION:
            self.run_subtraction(b)
        seq = BlockSequence(self.seed, 'main_b%d' % b)
        seq.pregenerate(N_MINIS_PER_BLOCK + 1)  # +1 buffer; count-based stop
        self.show_for(PRE_BLOCK_FIXATION, self.draw_grid_fix)
        self.block_paused = 0.0
        block_clock = core.Clock()
        if USE_DISTRACTOR:
            self.next_distractor = random.uniform(DISTRACTOR_MIN, DISTRACTOR_MAX)
        ctx_base = {'phase_label': 'phase2_main', 'block': b, 'log': self.main_log,
                    'feedback': False, 'block_clock': block_clock}
        n = 0
        warm = seq.warmup_trials()
        self.plan(warm)
        for t in warm:
            n += 1
            self.run_trial(t, dict(ctx_base, mini_block=0, trial_in_block=n, trial_in_mini=n))
        n_minis = 0
        stop_reason = ''
        while n_minis < N_MINIS_PER_BLOCK:
            mini = seq.next_mini_block()
            planned = self.plan(mini)
            n_minis += 1
            stop_reason = 'reached N_MINIS_PER_BLOCK=%d' % N_MINIS_PER_BLOCK
            for j, t in enumerate(mini, 1):
                n += 1
                self.run_trial(t, dict(ctx_base, mini_block=n_minis, trial_in_block=n,
                                       trial_in_mini=j))
        active = block_clock.getTime() - self.block_paused
        wall = block_clock.getTime()
        info = {'block': b, 'mini_blocks': n_minis, 'trials_incl_warmup': n,
                'active_s': round(active, 3), 'paused_s': round(self.block_paused, 3),
                'wall_s': round(wall, 3)}
        self.block_summaries.append(info)
        self.main_log.sync(); self.event_log.sync()
        self.log_event('BLOCK_END', 'mini_blocks=%d trials=%d active_s=%.3f paused_s=%.3f wall_s=%.3f | %s | '
                       'gen attempts=%d dead_ends=%d rejections=%d'
                       % (n_minis, n, active, self.block_paused, wall, stop_reason,
                          seq.stats['attempts'], seq.stats['dead_ends'],
                          seq.stats['validation_rejections']))

    # ---------------- serial subtraction (optional) ----------------
    def run_subtraction(self, b):
        rng = random.Random("%s|sub|%d" % (self.seed, b))
        start = rng.randint(SUBTRACTION_MIN_START, SUBTRACTION_MAX_START)
        expected, attempts, correct, typed = start, 0, 0, ''
        self.msg.text = fix_persian(TEXT['sub_instr'] % (start, SUBTRACTION_STEP))
        self.show_for(2.5, self.msg.draw)
        t0 = self.clock.getTime()
        self.kb.clearEvents()
        digit = {str(i): str(i) for i in range(10)}
        digit.update({'num_%d' % i: str(i) for i in range(10)})
        while self.clock.getTime() - t0 < SUBTRACTION_DURATION:
            self.input_text.text = typed if typed else '_'
            self.input_text.draw()
            self.win.flip()
            for k in self.kb.getKeys(waitRelease=False, clear=True):
                n = k.name
                self._check_exit(n)
                if n in digit:
                    typed += digit[n]
                elif n in ('minus', 'num_subtract') and typed == '':
                    typed = '-'
                elif n == 'backspace':
                    typed = typed[:-1]
                elif n in ('return', 'num_enter') and typed not in ('', '-'):
                    attempts += 1
                    expected -= SUBTRACTION_STEP
                    correct += int(typed == str(expected))
                    typed = ''
        self.log_event('SUBTRACTION', 'start=%d attempts=%d correct=%d' % (start, attempts, correct))

    # ---------------- VAS + interval ----------------
    def run_vas_item(self, question, low, high):
        vw = min(600, self.W * 0.6)
        x0, x1 = -vw / 2, vw / 2
        line = visual.Line(self.win, start=(x0, 0), end=(x1, 0), lineColor='white', lineWidth=4)
        tick0 = visual.Line(self.win, start=(x0, -18), end=(x0, 18), lineColor='white', lineWidth=4)
        tick1 = visual.Line(self.win, start=(x1, -18), end=(x1, 18), lineColor='white', lineWidth=4)
        marker = visual.Line(self.win, start=(0, -30), end=(0, 30), lineColor='yellow', lineWidth=6)
        centre_dot = visual.Circle(self.win, radius=7, pos=(0, 0), fillColor='white',
                                   lineColor='white')      # midpoint reference, no label
        qtxt = visual.TextStim(self.win, text=fix_persian(question), pos=(0, 170), height=28,
                               wrapWidth=self.W * 0.9, font=FONT, color='white')
        l_txt = visual.TextStim(self.win, text=fix_persian(low if VAS_LOW_ON_LEFT else high),
                                pos=(x0, -55), height=22, wrapWidth=260, font=FONT, color='white')
        r_txt = visual.TextStim(self.win, text=fix_persian(high if VAS_LOW_ON_LEFT else low),
                                pos=(x1, -55), height=22, wrapWidth=260, font=FONT, color='white')
        hint = visual.TextStim(self.win, text=fix_persian(TEXT['vas_hint']), pos=(0, 95),
                               height=20, wrapWidth=self.W * 0.9, font=FONT, color='lightgrey')
        bw, bh, by = 160, 56, -190
        btn = visual.Rect(self.win, width=bw, height=bh, pos=(0, by), lineColor='white',
                          fillColor='darkgreen')
        btn_t = visual.TextStim(self.win, text=fix_persian(TEXT['vas_confirm']), pos=(0, by),
                                height=26, font=FONT, color='white')
        self.win.mouseVisible = True
        value = None
        frac = None
        t_first = None
        t0 = self.clock.getTime()
        prev = bool(self.mouse.getPressed()[0])
        self.kb.clearEvents()
        confirmed = False
        while not confirmed:
            pressed = bool(self.mouse.getPressed()[0])
            mx, my = self.mouse.getPos()
            if pressed and (x0 - 20 <= mx <= x1 + 20) and (-60 <= my <= 60):
                frac = (min(max(mx, x0), x1) - x0) / (x1 - x0)
                value = frac * 100.0 if VAS_LOW_ON_LEFT else (1 - frac) * 100.0
                if t_first is None:
                    t_first = self.clock.getTime() - t0
            click = pressed and not prev
            if value is not None and click and abs(mx) <= bw / 2 and abs(my - by) <= bh / 2:
                confirmed = True
            prev = pressed
            qtxt.draw(); hint.draw(); line.draw(); tick0.draw(); tick1.draw()
            centre_dot.draw()
            l_txt.draw(); r_txt.draw()
            if value is not None:
                marker.start = (x0 + frac * (x1 - x0), -30)
                marker.end = (x0 + frac * (x1 - x0), 30)
                marker.draw()
                btn.draw(); btn_t.draw()
            self.win.flip()
            for k in self.kb.getKeys(waitRelease=False, clear=True):
                self._check_exit(k.name)
                if k.name == CONTINUE_KEY and value is not None:
                    confirmed = True
        t_conf = self.clock.getTime() - t0
        self.win.mouseVisible = False
        return round(value, 2), t_first, t_conf

    def run_interval_vas(self, after_block):
        self.phase = 'phase3_interval'
        self.cur_block = after_block
        t0 = self.clock.getTime()
        self.log_event('VAS_START', 'after_block=%d' % after_block)
        row = {'participant': self.participant, 'session': self.session,
               'condition': self.condition, 'seed': self.seed, 'after_block': after_block,
               'onset_clock_s': round(t0, 4), 'interval_nominal_s': INTERVAL_DURATION}
        for key, q, lo, hi in VAS_ITEMS:
            v, rt1, rt2 = self.run_vas_item(q, lo, hi)
            row['VAS_' + key] = v
            row['VAS_%s_RT' % key] = rt1
            row['VAS_%s_RT_confirm' % key] = rt2
        elapsed = self.clock.getTime() - t0
        # never cut a VAS short; only fill up to the nominal interval if finished early
        while True:
            remaining = INTERVAL_DURATION - (self.clock.getTime() - t0)
            if remaining <= 0:
                break
            self.msg.text = fix_persian(TEXT['rest'] % int(math.ceil(remaining)))
            self.msg.draw()
            self.win.flip()
            for k in self.kb.getKeys(waitRelease=False, clear=True):
                self._check_exit(k.name)
        total = self.clock.getTime() - t0
        row['interval_actual_s'] = round(total, 3)
        row['interval_extended'] = elapsed > INTERVAL_DURATION
        self.vas_log.write(row)
        self.vas_log.sync()
        self.log_event('VAS_END', 'after_block=%d interval_s=%.3f extended=%s'
                       % (after_block, total, elapsed > INTERVAL_DURATION))

    # ---------------- Phase 4 / finalize ----------------
    def phase4_end(self):
        self.phase = 'phase4_end'
        self.log_event('TASK_COMPLETE')
        self.wait_for([CONTINUE_KEY], text=TEXT['end'])

    def finalize(self):
        try:
            if self.logs_open:
                if self.emergency:
                    self.log_event('EMERGENCY_EXIT', 'last_trial=%s' % self.last_trial)
                summary = {
                    'participant': self.participant, 'session': self.session,
                    'condition': self.condition, 'seed': self.seed,
                    'refresh_rate': round(self.fps, 4) if self.fps else None,
                    'emergency_exit': self.emergency, 'last_trial': str(self.last_trial),
                    'trials_total': self.trial_global, 'pause_count': self.pause_count,
                    'pause_duration': round(self.pause_total, 3),
                    'practice_skipped': self.practice_info['skipped'],
                    'practice_runs': self.practice_info['runs'],
                    'practice_last_accuracy': self.practice_info['last_accuracy'],
                    'practice_criterion_met': self.practice_info['criterion_met'],
                    'practice_by_stage': self.practice_info.get('by_stage'),
                    'blocks': str(self.block_summaries),
                    'target_pct': TARGET_PCT, 'lure1_pct': LURE1_PCT, 'lure3_pct': LURE3_PCT,
                    'neither_pct': NEITHER_PCT, 'script_version': 'spatial2back_v3'}
                with open(self.summary_path, 'w', newline='', encoding='utf-8') as f:
                    w = csv.DictWriter(f, fieldnames=list(summary.keys()), delimiter=';')
                    w.writeheader()
                    w.writerow({k: _fmt(v) for k, v in summary.items()})
        finally:
            for lg in ('main_log', 'practice_log', 'event_log', 'vas_log'):
                try:
                    getattr(self, lg).close()
                except Exception:
                    pass
            self.logs_open = False
            try:
                if self.win is not None:
                    self.win.close()
            except Exception:
                pass

    def run(self):
        ok = False
        try:
            self.setup()
            self.phase0()
            self.phase1_practice()
            self.phase2_main()
            self.phase4_end()
            ok = True
        except EmergencyExit:
            self.emergency = True
            print("EMERGENCY EXIT: data saved up to the last trial.")
        except Exception:
            traceback.print_exc()
            self.log_event('CRASH', traceback.format_exc().replace('\n', ' | ')[:500])
        finally:
            self.finalize()
        return ok


# =====================================================================
# MAIN
# =====================================================================
def main():
    try:
        preflight_sequence_check()
    except Exception as e:
        print("\n*** SEQUENCE GENERATOR FAILED PRE-FLIGHT CHECK ***\n%s\n" % e)
        sys.exit(1)
    _load_psychopy()
    info = {'participant': '', 'session': ['1', '2'],
            'condition': ['auto', 'active', 'sham'],
            'skip_practice': False,
            'seed_override': ''}
    dlg = gui.DlgFromDict(info, title='Spatial 2-back (fatigue)',
                          order=['participant', 'session', 'condition',
                                 'skip_practice', 'seed_override'])
    if not dlg.OK or not str(info['participant']).strip():
        core.quit()
    try:
        exp = Experiment(info)
    except ValueError as e:
        print("ERROR:", e)
        core.quit()
        return
    exp.run()
    core.quit()


if __name__ == '__main__':
    main()
