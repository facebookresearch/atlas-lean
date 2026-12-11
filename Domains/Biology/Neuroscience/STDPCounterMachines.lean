/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Logic.Function.Iterate
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Dist
public import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Tauto

/-!
# Synaptic arithmetic for counter-machine simulation

The construction is formalized at module ports and sampled clock boundaries.
`exists_simulating_circuit` gives the simulation, `circuit_accepts_iff` handles acceptance,
and `timedBlock_fixed_period` checks execution against a common tick budget.

Cabessa's network stores a finite control state in an additive plastic synapse and each
unbounded counter in a geometric plastic synapse. The state trigger chain uses the absolute
state distance, as in the supplementary implementation: for the two-state transition from
state 1 to state 0, the signed formula in Algorithm 1, line 30, addresses barred cell 7
in a chain of length 3. The absolute-distance formula addresses barred cell 1.

A machine whose only row reads `0` from its initial state into a final state accepts `[0]`.
It has no ε detector: its terminal report is absence of detection, not a fired ε row.
Thus Eq. (7) compares labels only on executed transitions; Eqs. (6) and (8) also compare the
terminal configuration. The unread stack and final-state test determine acceptance at halt.
-/

@[expose] public section

namespace STDPCounterMachine

/-- For states `i`, `j` between zero and `m`, with `i ≠ j`, the one-based entry cell of
one of the two state chains is `3 * (m - |j - i|) + 1`. The chain is chosen by direction;
no connection is made for a self-transition. Subtraction in this formula is natural subtraction.
Sources: https://doi.org/10.1371/journal.pone.0223451, Fig. 9 and Algorithm 1, lines 27–31;
https://doi.org/10.1371/journal.pone.0223451.s001, `aut2net.py`, `aut_two_counter2net`. -/
def triggerIndex (m i j : ℕ) : ℕ := 3 * (m - Nat.dist i j) + 1

/-- For distinct states `i, j ≤ m`, the corrected entry cell belongs to the chain `1,…,3m`;
the suffix starting there contains exactly `|j - i|` triples of neurons. For a transition
from 1 to 0 in a two-state machine, the signed line-30 index is 7 (greater than 3),
whereas the absolute-distance entry is 1.
Sources: https://doi.org/10.1371/journal.pone.0223451, Fig. 9 and Algorithm 1, lines 27–31;
https://doi.org/10.1371/journal.pone.0223451.s001, `aut2net.py`, `aut_two_counter2net`. -/
theorem triggerIndex_spec {m i j : ℕ} (hi : i ≤ m) (hj : j ≤ m) (hne : i ≠ j) :
    1 ≤ triggerIndex m i j ∧ triggerIndex m i j ≤ 3 * m ∧
      3 * m + 1 - triggerIndex m i j = 3 * Nat.dist i j := by
  unfold triggerIndex Nat.dist
  omega

/-- Rule 1 clips the proposed weight to `[lo, hi]`. For successive pre/post activations
`p, q` and `p', q'`, the increment is `η * (⌊q'⌋⌊p⌋ - ⌊q⌋⌊p'⌋)`. In the network
`0 < lo < hi < 1`, `η > 0`, and activations belong to `[0,1]`.
Sources: https://doi.org/10.1371/journal.pone.0223451, Eq. (2) and Fig. 9;
https://doi.org/10.1371/journal.pone.0223451.s001, `aut2net.py`, `trigger_pattern_module`. -/
def statePlasticity (lo hi η w p q p' q' : ℚ) : ℚ :=
  max lo (min hi (w + η * ((⌊q'⌋ * ⌊p⌋ - ⌊q⌋ * ⌊p'⌋ : ℤ) : ℚ)))

/-- Rule 2 on two successive pre/post spike pairs `(p,q)` and `(p',q')`, each in `{0,1}²`:
for `d = q' p - q p'`, add half the remaining gap to one if `d = 1`, subtract the gap
with a lower bound of zero if `d = -1`, and otherwise leave the weight unchanged.
Sources: https://doi.org/10.1371/journal.pone.0223451, Eq. (3) and Fig. 11;
https://doi.org/10.1371/journal.pone.0223451.s001, `aut2net.py`, `counter_module`. -/
def counterPlasticity (w p q p' q' : ℚ) : ℚ :=
  let d := q' * p - q * p'
  if d = 1 then w + (1 - w) / 2 else if d = -1 then max (w - (1 - w)) 0 else w

/-- A counter containing `c` is encoded by the rational weight `1 - (1/2)^c`.
Sources: https://doi.org/10.1371/journal.pone.0223451, Eq. (3), “Counter module”;
https://doi.org/10.1371/journal.pone.0223451.s001, `aut2net.py`, `counter_module`. -/
def counterWeight (c : ℕ) : ℚ := 1 - (1 / 2 : ℚ) ^ c

private theorem counterWeight_zero : counterWeight 0 = 0 := by norm_num [counterWeight]

private theorem counterWeight_succ (c : ℕ) :
    counterWeight (c + 1) = (1 + counterWeight c) / 2 := by
  unfold counterWeight
  rw [pow_succ]
  ring

private theorem weight_bounds (c : ℕ) : 0 ≤ counterWeight c ∧ counterWeight c < 1 := by
  induction c with
  | zero => rw [counterWeight_zero]; norm_num
  | succ c ih => rw [counterWeight_succ]; constructor <;> linarith [ih.1, ih.2]

/-- At any counter value `c`, a presynaptic spike followed by a postsynaptic spike increments
the encoded counter, and the opposite order decrements it with saturation at zero.
Sources: https://doi.org/10.1371/journal.pone.0223451, Eq. (3) and Fig. 11;
https://doi.org/10.1371/journal.pone.0223451.s001, `aut2net.py`, `counter_module`. -/
theorem counterPlasticity_spec (c : ℕ) :
    counterPlasticity (counterWeight c) 1 0 0 1 = counterWeight (c + 1) ∧
      counterPlasticity (counterWeight c) 0 1 1 0 = counterWeight (c - 1) := by
  constructor
  · rw [counterWeight_succ]
    norm_num [counterPlasticity]
    ring
  · cases c with
    | zero => norm_num [counterPlasticity, counterWeight_zero]
    | succ c =>
      simp only [Nat.add_sub_cancel, counterWeight_succ]
      norm_num [counterPlasticity]
      rw [max_eq_left (by linarith [(weight_bounds c).1])]
      ring

/-- A binary stack, top bit first, is encoded in base four using digit one for `false` and
three for `true`. The empty stack has code zero.
Sources: https://doi.org/10.1371/journal.pone.0223451, “Stack encoding” and Fig. 6;
https://doi.org/10.1371/journal.pone.0223451.s001, `aut2net.py`, `input_encoder_module`. -/
def stackWeight : List Bool → ℚ
  | [] => 0
  | b :: w => (stackWeight w + (if b then 3 else 1)) / 4

private theorem stack_bounds (w : List Bool) : 0 ≤ stackWeight w ∧ stackWeight w < 1 := by
  induction w with
  | nil => norm_num [stackWeight]
  | cons b w ih => cases b <;> simp only [stackWeight, Bool.false_eq_true, ↓reduceIte] <;>
      constructor <;> linarith [ih.1, ih.2]

/-- The rational linear sigmoid clips its input to the closed unit interval.
Sources: https://doi.org/10.1371/journal.pone.0223451, Eq. (1);
https://doi.org/10.1371/journal.pone.0223451.s001, `aut2net.py`. -/
def sigmoid (v : ℚ) := max 0 (min 1 v)

/-- The top signal for a rational stack code `v` is the clipped value `4v-2`.
Sources: https://doi.org/10.1371/journal.pone.0223451, “Stack encoding”;
https://doi.org/10.1371/journal.pone.0223451.s001, `aut2net.py`. -/
def topSignal (v : ℚ) := sigmoid (4 * v - 2)

/-- The tail signal for a rational stack code `v` clips `4v-2 top(v)-1`.
Sources: https://doi.org/10.1371/journal.pone.0223451, “Stack encoding”;
https://doi.org/10.1371/journal.pone.0223451.s001, `aut2net.py`. -/
def popSignal (v : ℚ) := sigmoid (4 * v - 2 * topSignal v - 1)

private theorem top_pop (b : Bool) (w : List Bool) :
    topSignal (stackWeight (b :: w)) = (if b then 1 else 0) ∧
      popSignal (stackWeight (b :: w)) = stackWeight w := by
  obtain ⟨h₀, h₁⟩ := stack_bounds w
  have ht : topSignal (stackWeight (b :: w)) = (if b then 1 else 0) := by
    cases b <;> simp only [stackWeight, topSignal, sigmoid, Bool.false_eq_true, ↓reduceIte]
    · rw [min_eq_right (by linarith), max_eq_left (by linarith)]
    · rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
  refine ⟨ht, ?_⟩
  unfold popSignal
  rw [ht]
  cases b <;> simp only [stackWeight, sigmoid, Bool.false_eq_true, ↓reduceIte] <;>
    rw [min_eq_right (by linarith), max_eq_right (by linarith)] <;> ring

/-- Starting at `w`, the remaining `r` triples of the activated state chain apply Eq. (2)
`r` times. Each triple drives pre then post if `up` is true, and post then pre otherwise;
the quiet step separating adjacent pairs has zero spike product.
Sources: https://doi.org/10.1371/journal.pone.0223451, Eq. (2), Figs. 9–10;
https://doi.org/10.1371/journal.pone.0223451.s001, `aut2net.py`, `trigger_pattern_module`. -/
def stateTrain (lo hi η : ℚ) (up : Bool) : ℕ → ℚ → ℚ
  | 0, w => w
  | r + 1, w => stateTrain lo hi η up r (if up then statePlasticity lo hi η w 1 0 0 1
      else statePlasticity lo hi η w 0 1 1 0)

private theorem train_up (lo hi η : ℚ) (hη : 0 < η) (r i : ℕ)
    (hhi : lo + (i + r : ℕ) * η ≤ hi) :
    stateTrain lo hi η true r (lo + i * η) = lo + (i + r : ℕ) * η := by
  induction r generalizing i with
  | zero => simp [stateTrain]
  | succ r ih =>
    have h : lo + (i + 1 : ℕ) * η ≤ hi := le_trans (by gcongr; omega) hhi
    have h' : lo ≤ lo + i * η + η := by nlinarith [Nat.cast_nonneg (α := ℚ) i]
    have he : lo + i * η + η = lo + (i + 1 : ℕ) * η := by push_cast; ring
    simp only [stateTrain, ↓reduceIte]
    unfold statePlasticity
    norm_num only [Int.floor_one, Int.floor_zero, one_mul, zero_mul, sub_zero, Int.cast_one,
      mul_one]
    rw [he, min_eq_right h, max_eq_right (he ▸ h')]
    have idx : i + 1 + r = i + (r + 1) := by omega
    simpa only [idx] using ih (i + 1) (idx.symm ▸ hhi)

private theorem train_down (lo hi η : ℚ) (hη : 0 < η) (r j : ℕ)
    (hhi : lo + (j + r : ℕ) * η ≤ hi) :
    stateTrain lo hi η false r (lo + (j + r : ℕ) * η) = lo + j * η := by
  induction r with
  | zero => simp [stateTrain]
  | succ r ih =>
    have h : lo + (j + r : ℕ) * η ≤ hi := le_trans (by gcongr; omega) hhi
    have h' : lo ≤ lo + (j + r : ℕ) * η := le_add_of_nonneg_right (by positivity)
    have he : lo + (j + (r + 1) : ℕ) * η + η * (-1) = lo + (j + r : ℕ) * η := by
      push_cast
      ring
    simp only [stateTrain, Bool.false_eq_true, ↓reduceIte]
    unfold statePlasticity
    norm_num only [Int.floor_one, Int.floor_zero, one_mul, zero_mul, zero_sub, Int.cast_neg,
      Int.cast_one]
    rw [he, min_eq_right h, max_eq_right h', ih h]

/-- The number of full neuron triples at and after the selected one-based entry cell in a chain
of length `3m` is `(3m+1-triggerIndex m i j)/3`, with natural subtraction and division.
Sources: https://doi.org/10.1371/journal.pone.0223451, Fig. 9 and Algorithm 1;
https://doi.org/10.1371/journal.pone.0223451.s001, `aut2net.py`, `trigger_pattern_module`. -/
def trainLength (m i j : ℕ) := (3 * m + 1 - triggerIndex m i j) / 3

/-- For any `i, j ≤ m`, positive step `η` and upper bound `lo + m * η ≤ hi`, triggering the
corrected chain at its entry cell changes the encoded weight `lo + i * η` to `lo + j * η`.
Equal states require no trigger. The sign chooses the chain and the suffix determines its length.
Sources: https://doi.org/10.1371/journal.pone.0223451, Eq. (2), Fig. 9 and Algorithm 1;
https://doi.org/10.1371/journal.pone.0223451.s001, `aut2net.py`, `aut_two_counter2net`. -/
theorem stateTrain_spec {m i j : ℕ} (hi : i ≤ m) (hj : j ≤ m) {lo top η : ℚ}
    (hη : 0 < η) (hhi : lo + m * η ≤ top) :
    stateTrain lo top η (decide (i < j)) (trainLength m i j) (lo + i * η) = lo + j * η := by
  rcases lt_trichotomy i j with h | rfl | h
  · have hd := (triggerIndex_spec hi hj h.ne).2.2
    have e : i + (j - i) = j := by omega
    have count : trainLength m i j = j - i := by
      unfold trainLength
      rw [hd, Nat.dist_eq_sub_of_le h.le]
      omega
    rw [count, decide_eq_true h]
    have hh : lo + (i + (j - i) : ℕ) * η ≤ top := by rw [e]; exact le_trans (by gcongr) hhi
    simpa only [e] using train_up lo top η hη (j - i) i hh
  · simp [trainLength, triggerIndex, stateTrain]
  · have hd := (triggerIndex_spec hi hj h.ne').2.2
    have count : trainLength m i j = i - j := by
      unfold trainLength
      rw [hd, Nat.dist_eq_sub_of_le_right h.le]
      omega
    rw [count, decide_eq_false (by omega : ¬ i < j)]
    have e : j + (i - j) = i := by omega
    have hh : lo + (j + (i - j) : ℕ) * η ≤ top := by rw [e]; exact le_trans (by gcongr) hhi
    simpa only [e] using train_down lo top η hη (i - j) j hh

/-- The three allowed instructions on an individual counter: increment, saturating decrement,
or no change.
Sources: https://doi.org/10.1371/journal.pone.0223451, “Counter machines”, Algorithm 1;
https://doi.org/10.1371/journal.pone.0223451.s001, `aut2net.py`, `aut_two_counter2net`. -/
inductive Op where
  | push | pop | stay
  deriving DecidableEq

/-- A transition row consists of a source state, a binary or ε label, the `k` nonzero flags,
a destination state and one of the three instructions for each counter. States run from 0 to `m`.
Sources: https://doi.org/10.1371/journal.pone.0223451, Algorithm 1, lines 7–11 and 19–46;
https://doi.org/10.1371/journal.pone.0223451.s001, `aut2net.py`, `aut_two_counter2net`. -/
structure Row (m k : ℕ) where
  src : Fin (m + 1)
  label : Option Bool
  flags : Fin k → Bool
  dst : Fin (m + 1)
  ops : Fin k → Op

/-- A deterministic binary-input machine with `m+1` states (initial state zero), `k` counters,
a finite transition table and final-state flags. Matching rows have one target and instruction
vector; an ε row excludes a regular row at the same state and nonzero flags.
Sources: https://doi.org/10.1371/journal.pone.0223451, “Counter machines” and Algorithm 1;
https://doi.org/10.1371/journal.pone.0223451.s001, `aut2net.py`, `aut_two_counter2net`. -/
structure Machine (m k : ℕ) where
  rows : List (Row m k)
  final : Fin (m + 1) → Bool
  uniqueKey : ∀ r ∈ rows, ∀ s ∈ rows, r.src = s.src → r.flags = s.flags → r.label = s.label → r = s
  distinctRows : rows.Nodup
  exclusive : ∀ r ∈ rows, ∀ s ∈ rows, r.src = s.src → r.flags = s.flags →
    r.label = none → s.label = none

/-- A machine configuration retains the current state, the unread word, and the `k` natural
counter values, including at a halt.
Sources: https://doi.org/10.1371/journal.pone.0223451, Eq. (4);
https://doi.org/10.1371/journal.pone.0223451.s001, `aut2net.py`, `aut_two_counter2net`. -/
structure Config (m k : ℕ) where
  state : Fin (m + 1)
  unread : List Bool
  counters : Fin k → ℕ

/-- Apply a push, saturating pop, or identity operation to a natural counter.
Sources: https://doi.org/10.1371/journal.pone.0223451, Eq. (4);
https://doi.org/10.1371/journal.pone.0223451.s001, `aut2net.py`. -/
def act : Op → ℕ → ℕ
  | .push, c => c + 1
  | .pop, c => c - 1
  | .stay, c => c

/-- Find the transition row with the given label, source state and zero-test flags.
Sources: https://doi.org/10.1371/journal.pone.0223451, Eq. (4);
https://doi.org/10.1371/journal.pone.0223451.s001, `aut2net.py`. -/
def lookup {m k : ℕ} (M : Machine m k) (c : Config m k) (a : Option Bool) :=
  M.rows.find? fun r => decide (r.src = c.state ∧ r.label = a ∧
    ∀ j, r.flags j = decide (0 < c.counters j))

/-- Take the row destination and instructions and retain the stated unread suffix.
Sources: https://doi.org/10.1371/journal.pone.0223451, Eq. (4);
https://doi.org/10.1371/journal.pone.0223451.s001, `aut2net.py`. -/
def move {m k : ℕ} (c : Config m k) (r : Row m k) (w : List Bool) : Config m k :=
  ⟨r.dst, w, fun j => act (r.ops j) (c.counters j)⟩

/-- Try an ε-transition first, leaving the input untouched. Otherwise try the transition on
the leading bit and remove it on success. Return `none` if neither transition exists; report
the label separately from the successor, so an executed ε is distinct from a halt.
Sources: https://doi.org/10.1371/journal.pone.0223451, Eq. (4), “Counter machines”;
https://doi.org/10.1371/journal.pone.0223451.s001, `aut2net.py`, `aut_two_counter2net`. -/
def machineStep {m k : ℕ} (M : Machine m k) (c : Config m k) : Option (Option Bool × Config m k) :=
  match lookup M c none with
  | some r => some (none, move c r c.unread)
  | none => match c.unread with
    | [] => none
    | b :: w => (lookup M c (some b)).map fun r => (some b, move c r w)

/-- At a clock boundary the observed registers are the state-synapse weight, the analog
unread-stack code, and the `k` counter-synapse weights. The network registers carry no natural
counter, list of bits, or decoded control-state register.
Sources: https://doi.org/10.1371/journal.pone.0223451, Eqs. (5)–(8), Figs. 6, 9 and 11;
https://doi.org/10.1371/journal.pone.0223451.s001, `aut2net.py`, `aut_two_counter2net`. -/
structure Registers (k : ℕ) where
  control : ℚ
  stack : ℚ
  counts : Fin k → ℚ

/-- With lower weight `lo` and step `η`, encode state `i` as `lo + i * η`, unread bits by
their base-four stack code, and each counter `c` by `1 - 2⁻ᶜ`.
Sources: https://doi.org/10.1371/journal.pone.0223451, Eqs. (6)–(8) and “Stack encoding”;
https://doi.org/10.1371/journal.pone.0223451.s001, `aut2net.py`, `aut_two_counter2net`. -/
def encode {m k : ℕ} (lo η : ℚ) (c : Config m k) : Registers k :=
  ⟨lo + c.state.val * η, stackWeight c.unread, fun j => counterWeight (c.counters j)⟩

/-- A Boolean neuron spikes exactly at rational input at least one.
Sources: https://doi.org/10.1371/journal.pone.0223451, Eq. (1);
https://doi.org/10.1371/journal.pone.0223451.s001, `aut2net.py`. -/
def threshold (x : ℚ) : Bool := decide (1 ≤ x)

private theorem sense_count (c : ℕ) : threshold (counterWeight c + 1/2) = decide (0 < c) := by
  cases c with
  | zero => norm_num [threshold, counterWeight_zero]
  | succ c =>
    have h : 1 ≤ counterWeight (c + 1) + 1/2 := by
      rw [counterWeight_succ]
      linarith [(weight_bounds c).1]
    exact (decide_eq_true h).trans (decide_eq_true (Nat.succ_pos c)).symm

/-- A row matches its label, both state-comparator thresholds, and all counter flags.
Sources: https://doi.org/10.1371/journal.pone.0223451, Fig. 13;
https://doi.org/10.1371/journal.pone.0223451.s001, `aut2net.py`. -/
def responds {m k : ℕ} (lo η : ℚ) (x : Registers k) (a : Option Bool) (r : Row m k) :=
  let v := lo + r.src.val * η
  decide (r.label = a ∧ threshold (1 - v + x.control) = true ∧
    threshold (1 + v - x.control) = true ∧ ∀ j, r.flags j = threshold (x.counts j + 1/2))

private theorem responds_encode {m k : ℕ} (lo η : ℚ) (hη : 0 < η) (c : Config m k) (a : Option Bool)
    (r : Row m k) : responds lo η (encode lo η c) a r = decide (r.src = c.state ∧
      r.label = a ∧ ∀ j, r.flags j = decide (0 < c.counters j)) := by
  have key : (1 ≤ 1 - (lo + r.src.val * η) + (lo + c.state.val * η) ∧
      1 ≤ 1 + (lo + r.src.val * η) - (lo + c.state.val * η)) ↔ r.src = c.state := by
    constructor
    · intro ⟨h₁, h₂⟩
      apply Fin.ext
      have he : (r.src.val : ℚ) * η = c.state.val * η := by linarith
      exact_mod_cast (mul_right_cancel₀ hη.ne' he)
    · intro h
      rw [h]
      constructor <;> linarith
  simp only [responds, encode, sense_count]
  apply decide_eq_decide.mpr
  simp only [threshold, decide_eq_true_eq]
  tauto

private theorem src_of_lookup {m k : ℕ} {M : Machine m k} {c : Config m k} {a r}
    (h : lookup M c a = some r) : r.src = c.state := by
  have h' := List.find?_some (show M.rows.find? _ = some r from h)
  exact (of_decide_eq_true h').1

/-- The configuration after exactly `n` executed transitions in a partial labelled deterministic
system. The initial sample always exists; the terminal sample exists, but any later sample is
`none`. This applies to every finite prefix of a divergent run as well.
Sources: https://doi.org/10.1371/journal.pone.0223451, Eqs. (4)–(5);
https://doi.org/10.1371/journal.pone.0223451.s001, `aut2net.py`, `aut_two_counter2net`. -/
def sample {α : Type*} (step : α → Option (Option Bool × α)) (start : α) : ℕ → Option α
  | 0 => some start
  | n + 1 => (sample step start n).bind fun x => (step x).map Prod.snd

/-- A configuration accepts at halt precisely when there is no machine step, the unread word
is empty and the current state is final. There is no outgoing transition label to inspect.
Sources: https://doi.org/10.1371/journal.pone.0223451, “Counter machines”, after Eq. (4);
https://doi.org/10.1371/journal.pone.0223451.s001, `aut2net.py`, `aut_two_counter2net`. -/
def acceptingHalt {m k : ℕ} (M : Machine m k) (c : Config m k) : Prop :=
  machineStep M c = none ∧ c.unread = [] ∧ M.final c.state = true

/-- State of the nine internal and output cells of the counter module, apart from its three
input ports. The last coordinate is the plastic weight from `pre` to `post`.
Sources: https://doi.org/10.1371/journal.pone.0223451, Fig. 11 and Eq. (3);
https://doi.org/10.1371/journal.pone.0223451.s001, `aut2net.py`, `counter_module`. -/
structure CounterCells where
  pre : ℚ
  post : ℚ
  zeroOut : ℚ
  nonzeroOut : ℚ
  d₁ : ℚ
  d₂ : ℚ
  d₃ : ℚ
  d₄ : ℚ
  d₅ : ℚ
  weight : ℚ

/-- At rest all Boolean cells are silent and the synapse retains the rational weight `w`.
Sources: https://doi.org/10.1371/journal.pone.0223451, Fig. 11;
https://doi.org/10.1371/journal.pone.0223451.s001, `aut2net.py`, `counter_module`. -/
def restingCounter (w : ℚ) : CounterCells := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, w⟩

/-- A hard-threshold output as a rational activation: one at inputs at least one, zero below.
Sources: https://doi.org/10.1371/journal.pone.0223451, Eq. (1);
https://doi.org/10.1371/journal.pone.0223451.s001, `RNN_simulator.py`. -/
def spike (v : ℚ) : ℚ := if 1 ≤ v then 1 else 0

/-- One synchronous step of Fig. 11 with the current push, pop and test port activations.
The pre/post cells are thresholded using the *old* weight. Only then is the new plastic value
computed from old and new spikes; the remaining seven cells update in parallel.
Sources: https://doi.org/10.1371/journal.pone.0223451, Eqs. (1), (3), Fig. 11;
https://doi.org/10.1371/journal.pone.0223451.s001, `aut2net.py`, `counter_module`. -/
def counterTick (push pop test : ℚ) (s : CounterCells) : CounterCells :=
  let p := spike (push + s.post + test - s.d₂)
  let q := spike (s.weight * s.pre + pop + s.d₁ + s.d₅ / 2)
  ⟨p, q, spike (s.d₃ - s.d₂), spike ((s.pre + s.d₃) / 2), spike push,
    spike (s.post + s.d₁), spike s.d₄, spike s.d₅, spike test,
    counterPlasticity s.weight s.pre s.post p q⟩

private theorem silent_lt (v : ℚ) (h : v < 1) : spike v = 0 := by simp [spike, h.not_ge]

private theorem active_ge (v : ℚ) (h : 1 ≤ v) : spike v = 1 := by simp [spike, h]

/-- Starting with the counter module at rest at `1 - 2⁻ᶜ`, one push pulse and four quiet
steps restore quiescence with counter `c+1`; one pop pulse does so with `c-1` (truncated).
These are clock steps of the threshold circuit, not applications of the counter instructions.
Sources: https://doi.org/10.1371/journal.pone.0223451, Fig. 11, Eqs. (1), (3);
https://doi.org/10.1371/journal.pone.0223451.s001, `aut2net.py`, `counter_module`. -/
theorem counterTick_push_pop (c : ℕ) :
    (counterTick 0 0 0)^[4] (counterTick 1 0 0 (restingCounter (counterWeight c))) =
      restingCounter (counterWeight (c + 1)) ∧
    (counterTick 0 0 0)^[4] (counterTick 0 1 0 (restingCounter (counterWeight c))) =
      restingCounter (counterWeight (c - 1)) := by
  have u : counterWeight c + (1 - counterWeight c) / 2 = counterWeight (c + 1) := by
    rw [counterWeight_succ]; ring
  have d : max (counterWeight c - (1 - counterWeight c)) 0 = counterWeight (c - 1) := by
    have h := (counterPlasticity_spec c).2
    norm_num [counterPlasticity] at h
    exact h
  have hmin := (weight_bounds c).1
  have hmax := (weight_bounds c).2
  have hp := (weight_bounds (c + 1)).2
  have hd := (weight_bounds (c - 1)).2
  have a : spike (counterWeight c + 1) = 1 := active_ge _ (by linarith)
  have b : spike (counterWeight c) = 0 := silent_lt _ hmax
  have e : spike (counterWeight (c - 1)) = 0 := silent_lt _ hd
  norm_num [Function.iterate_succ_apply', counterTick, restingCounter, counterPlasticity,
    a, b, e, u, d, spike, not_le.mpr hmax, not_le.mpr hd, not_le.mpr hp, hmin]

/-- From a resting counter, the Fig. 11 test pulse produces the zero/nonzero response four
steps later and leaves the original weight and all cells at rest after the fifth step, for every
natural counter including zero. A nonzero test can transiently potentiate the synapse.
Sources: https://doi.org/10.1371/journal.pone.0223451, Figs. 11–12, Eq. (3);
https://doi.org/10.1371/journal.pone.0223451.s001, `aut2net.py`, `counter_module`. -/
theorem counterTick_test (c : ℕ) :
    let z := (counterTick 0 0 0)^[3] (counterTick 0 0 1 (restingCounter (counterWeight c)))
    z.zeroOut = (if c = 0 then 1 else 0) ∧ z.nonzeroOut = (if c = 0 then 0 else 1) ∧
      counterTick 0 0 0 z = restingCounter (counterWeight c) := by
  cases c with
  | zero => norm_num [Function.iterate_succ_apply', counterWeight, counterTick, restingCounter,
      counterPlasticity, spike, max_def]
  | succ c =>
    let w := counterWeight (c + 1)
    have h : 1 ≤ w + 1/2 := by
      dsimp [w]
      rw [counterWeight_succ]
      linarith [(weight_bounds c).1]
    have hw := (weight_bounds (c + 1)).2
    have u : w + (1 - w) / 2 = counterWeight (c + 2) := by
      rw [counterWeight_succ (c + 1)]; dsimp [w]; ring
    have d := (counterPlasticity_spec (c + 2)).2
    norm_num [counterPlasticity] at d
    change max (counterWeight (c + 2) - (1 - counterWeight (c + 2))) 0 = w at d
    change 1 ≤ counterWeight (c + 1) + 1 / 2 at h
    change counterWeight (c + 1) + (1 - counterWeight (c + 1)) / 2 = _ at u
    change max (counterWeight (c + 2) - (1 - counterWeight (c + 2))) 0 = counterWeight (c + 1) at d
    norm_num [Function.iterate_succ_apply', counterTick, restingCounter, counterPlasticity,
      spike, h, hw.not_ge, u, d, show 1 ≤ counterWeight (c + 1) + 2⁻¹ by simpa using h]

/-- For the finite table of a deterministic machine and a positive state spacing, the active
detectors on an encoded configuration and the requested label are either absent or exactly the
single matching row, not a choice of one among several. Duplicate rows are excluded.
Sources: https://doi.org/10.1371/journal.pone.0223451, Fig. 13, Algorithm 1 and Eq. (5);
https://doi.org/10.1371/journal.pone.0223451.s001, `aut2net.py`, `aut_two_counter2net`. -/
theorem detectors_unique {m k : ℕ} (M : Machine m k) (lo η : ℚ) (hη : 0 < η)
    (c : Config m k) (a : Option Bool) :
    M.rows.filter (responds lo η (encode lo η c) a) = (lookup M c a).toList := by
  let p : Row m k → Bool := responds lo η (encode lo η c) a
  have hp : ∀ r, p r = decide (r.src = c.state ∧ r.label = a ∧
      ∀ j, r.flags j = decide (0 < c.counters j)) := responds_encode lo η hη c a
  have hu : ∀ r ∈ M.rows, ∀ s ∈ M.rows, p r → p s → r = s := by
    intro r hr s hs h₁ h₂
    rw [hp, decide_eq_true_eq] at h₁ h₂
    exact M.uniqueKey r hr s hs (h₁.1.trans h₂.1.symm)
      (funext fun j => (h₁.2.2 j).trans (h₂.2.2 j).symm) (h₁.2.1.trans h₂.2.1.symm)
  have key : M.rows.find? p = lookup M c a := by unfold lookup; rw [funext hp]
  rw [← key, ← List.head?_filter]
  change M.rows.filter p = (M.rows.filter p).head?.toList
  have hn := M.distinctRows.filter p
  generalize hL : M.rows.filter p = l at hn ⊢
  cases l with
  | nil => rfl
  | cons r tail =>
    cases tail with
    | nil => rfl
    | cons s xs =>
      have hr : r ∈ M.rows.filter p := by rw [hL]; simp
      have hs : s ∈ M.rows.filter p := by rw [hL]; simp
      obtain ⟨hr', hpr⟩ := List.mem_filter.mp hr
      obtain ⟨hs', hps⟩ := List.mem_filter.mp hs
      have he := hu r hr' s hs' hpr hps
      exact False.elim ((List.nodup_cons.mp hn).1 (by simp [he]))

/-- The twenty internal storage and readout cells of the input module, in the order of Fig. 6.
The seven delay cells deliver the tick to the separate `read` port.
Sources: https://doi.org/10.1371/journal.pone.0223451, Fig. 6;
https://doi.org/10.1371/journal.pone.0223451.s001, `aut2net.py`, `input_encoder_module`. -/
structure InputCells where
  c1 : ℚ
  c2 : ℚ
  c3 : ℚ
  c4 : ℚ
  c5 : ℚ
  c6 : ℚ
  c7 : ℚ
  c8 : ℚ
  c9 : ℚ
  c10 : ℚ
  c11 : ℚ
  c12 : ℚ
  c13 : ℚ
  c14 : ℚ
  c15 : ℚ
  c16 : ℚ
  c17 : ℚ
  c18 : ℚ
  c19 : ℚ
  c20 : ℚ

/-- A synchronous update of the twenty cells of Fig. 6. The arguments are the current binary
input lines, end line and the next value of the delayed, ε-inhibited read request. Excitatory
and inhibitory signals enter the same weighted sum before thresholding or linear saturation.
Following the Fig. 6 caption and supplement, c8 detects zero and c9 detects one; the arrows
in the drawing interchange these two names and their outgoing coefficients.
Sources: https://doi.org/10.1371/journal.pone.0223451, Eqs. (1), (4), Fig. 6;
https://doi.org/10.1371/journal.pone.0223451.s001, `aut2net.py`, `input_encoder_module`. -/
def inputTick (z o stop read : ℚ) (s : InputCells) : InputCells :=
  ⟨sigmoid ((z + 3 * o + s.c1) / 4 - stop),
    sigmoid (s.c1 - z - o - s.c3 - 2 * s.c5 + 4 * s.c7), spike s.c4, spike (1 - z - o),
    sigmoid (4 * s.c2 - 2), spike (4 * s.c2), sigmoid s.c2, spike (s.c6 - s.c5), spike s.c5,
    sigmoid ((s.c8 + 3 * s.c9 + s.c11) / 4), sigmoid (s.c10 + s.c6 - 1),
    sigmoid (s.c10 + s.c13 - s.c15 - s.c16 - 2 * s.c17 + 4 * s.c18),
    sigmoid (s.c12 - 4 * s.c11 - s.c15), sigmoid (s.c12 + s.c13), read, spike s.c15,
    sigmoid (4 * s.c14 + 3 * s.c15 - 5), sigmoid (s.c14 + s.c15 - 1),
    spike (s.c14 + s.c16 - s.c17 - 1 / 4), spike s.c17⟩

private def loading (v : ℚ) : InputCells :=
  ⟨v,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩

private def revPhase (v t e a h : ℚ) : InputCells :=
  ⟨0,0,1,1,t,e,v,0,0,a,0,0,0,h,0,0,0,0,0,0⟩

private def unstack (s : InputCells) := inputTick 0 0 0 0 s

private def bitVal (b : Bool) : ℚ := if b then 1 else 0

private def signalTop : List Bool → ℚ
  | [] => 0
  | b :: _ => bitVal b

private def hasBit : List Bool → ℚ
  | [] => 0
  | _ :: _ => 1

private lemma clip_mid {v : ℚ} (h : 0 ≤ v) (h' : v ≤ 1) : sigmoid v = v := by
  simp [sigmoid, min_eq_right h', max_eq_right h]

private lemma clip_below {v : ℚ} (h : v ≤ 0) : sigmoid v = 0 := by
  rw [sigmoid, min_eq_right (by linarith), max_eq_left h]

private lemma sp_empty (w : List Bool) : spike (4 * stackWeight w) = hasBit w := by
  cases w with
  | nil => norm_num [stackWeight, spike, hasBit]
  | cons b w =>
    apply active_ge
    cases b <;> simp only [stackWeight, Bool.false_eq_true, ↓reduceIte] <;>
      linarith [(stack_bounds w).1]

private lemma input_top (w : List Bool) : sigmoid (4 * stackWeight w - 2) = signalTop w := by
  cases w with
  | nil => norm_num [sigmoid, stackWeight, signalTop]
  | cons b w => exact (top_pop b w).1

private lemma sp_code (w : List Bool) : sigmoid (stackWeight w) = stackWeight w :=
  clip_mid (stack_bounds w).1 (stack_bounds w).2.le

private lemma smallSignal0 : spike 0 = 0 := by
  norm_num [spike]

private lemma smallSignal1 : spike 1 = 1 := by
  norm_num [spike]

private lemma smallSignal2 : spike (-1) = 0 := by
  norm_num [spike]

private lemma smallSignal3 : spike (-(1 / 4 : ℚ)) = 0 := by
  norm_num [spike]

private lemma smallSignal4 : sigmoid 0 = 0 := by
  norm_num [sigmoid]

private lemma smallSignal5 : sigmoid 1 = 1 := by
  norm_num [sigmoid]

private lemma smallSignal6 : sigmoid (-1) = 0 := by
  norm_num [sigmoid]

private lemma smallSignal7 : sigmoid (-2) = 0 := by
  norm_num [sigmoid]

private lemma smallSignal8 : sigmoid (-5) = 0 := by
  norm_num [sigmoid]

attribute [local simp] smallSignal0 smallSignal1 smallSignal2 smallSignal3 smallSignal4
attribute [local simp] smallSignal5 smallSignal6 smallSignal7 smallSignal8

private lemma load_bit (b : Bool) (w : List Bool) :
    inputTick (bitVal (!b)) (bitVal b) 0 0 (loading (stackWeight w)) =
      loading (stackWeight (b :: w)) := by
  obtain ⟨h₀, h₁⟩ := stack_bounds w
  have neg : sigmoid (stackWeight w - 1) = 0 := clip_below (by linarith)
  have ap (d : ℚ) (hd : d = 1 ∨ d = 3) : sigmoid ((d + stackWeight w) / 4) =
      (stackWeight w + d) / 4 := by
    rw [clip_mid, add_comm]
    · rcases hd with rfl | rfl <;> linarith
    · rcases hd with rfl | rfl <;> linarith
  cases b <;> norm_num [bitVal, inputTick, loading, stackWeight, neg,
    ap 1 (Or.inl rfl), ap 3 (Or.inr rfl)]

private def sendBits : List Bool → InputCells → InputCells
  | [], s => s
  | b :: w, s => sendBits w (inputTick (bitVal (!b)) (bitVal b) 0 0 s)

private theorem send_bits (bits w : List Bool) :
    sendBits bits (loading (stackWeight w)) = loading (stackWeight (bits.reverse ++ w)) := by
  induction bits generalizing w with
  | nil => simp [sendBits]
  | cons b bs ih => simp [sendBits, load_bit, ih]

private lemma end_load (w : List Bool) :
    unstack (inputTick 0 0 1 0 (loading (stackWeight w))) =
      revPhase (stackWeight w) (signalTop w) (hasBit w) 0 0 := by
  let v := stackWeight w
  have hb := stack_bounds w
  have a : sigmoid (v / 4 - 1) = 0 := clip_below (by dsimp [v]; linarith [hb.2])
  have e : inputTick 0 0 1 0 (loading v) =
      ⟨0,v,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
    norm_num [inputTick, loading, a, show sigmoid v = v from sp_code w]
  rw [show stackWeight w = v from rfl, e]
  norm_num [unstack, inputTick, revPhase, v, sp_code, input_top, sp_empty]

private def revMiddle (b : Bool) (t a : ℚ) : InputCells :=
  ⟨0,t,1,1,0,0,0,bitVal (!b),bitVal b,0,a,a,0,0,0,0,0,0,0,0⟩

private lemma rev_next (b : Bool) (w acc : List Bool) (h : ℚ) (hh : h < 1) :
    unstack^[2] (revPhase (stackWeight (b :: w)) (signalTop (b :: w)) 1 (stackWeight acc) h) =
      revPhase (stackWeight w) (signalTop w) (hasBit w) (stackWeight (b :: acc))
        (stackWeight acc) := by
  let a := stackWeight acc
  have ha := stack_bounds acc
  have h₁ : sigmoid (4 * h - 5) = 0 := clip_below (by linarith)
  have h₂ : sigmoid (h - 1) = 0 := clip_below (by linarith)
  have h₃ : spike (h - 1 / 4) = 0 := silent_lt _ (by linarith)
  have hp : sigmoid (0 - 1 - 2 * bitVal b + 4 * stackWeight (b :: w)) = stackWeight w := by
    have e := (top_pop b w).2
    unfold popSignal at e
    rw [(top_pop b w).1] at e
    convert e using 2
    unfold bitVal
    ring
  have step₁ : unstack (revPhase (stackWeight (b :: w)) (signalTop (b :: w)) 1 a h) =
      revMiddle b (stackWeight w) a := by
    cases b <;> norm_num [unstack, revPhase, revMiddle, inputTick, bitVal, signalTop,
      a, sp_code, h₁, h₂, h₃] at hp ⊢ <;> simp_all
  rw [show (unstack^[2]) (revPhase (stackWeight (b :: w)) (signalTop (b :: w)) 1 a h) =
    unstack (unstack (revPhase (stackWeight (b :: w)) (signalTop (b :: w)) 1 a h)) from rfl, step₁]
  have hn : sigmoid (a - 4 * a) = 0 := clip_below (by dsimp [a]; linarith [ha.1])
  have hc : sigmoid ((bitVal (!b) + 3 * bitVal b + a) / 4) = stackWeight (b :: acc) := by
    convert sp_code (b :: acc) using 2
    cases b <;> simp only [bitVal, stackWeight, Bool.not_true, Bool.not_false, Bool.false_eq_true,
      ↓reduceIte, a] <;> ring
  norm_num [unstack, inputTick, revMiddle, revPhase, sp_empty, sp_code, input_top, hn, hc, a]

private def reverseScan (w : List Bool) (a h : ℚ) :=
  revPhase (stackWeight w) (signalTop w) (hasBit w) a h

private lemma reverse_scan (w acc : List Bool) (h : ℚ) (hh : h < 1) :
    ∃ h' < (1 : ℚ), unstack^[2 * w.length] (reverseScan w (stackWeight acc) h) =
      reverseScan [] (stackWeight (w.reverse ++ acc)) h' := by
  induction w generalizing acc h with
  | nil => exact ⟨h, hh, rfl⟩
  | cons b w ih =>
    obtain ⟨v, hv, hr⟩ := ih (b :: acc) (stackWeight acc) (stack_bounds acc).2
    refine ⟨v, hv, ?_⟩
    rw [List.length_cons, Nat.mul_add, Nat.mul_one, Function.iterate_add_apply]
    rw [show unstack^[2] (reverseScan (b :: w) (stackWeight acc) h) =
        reverseScan w (stackWeight (b :: acc)) (stackWeight acc) from rev_next b w acc h hh]
    simpa using hr

private def readyInput (v : ℚ) (phase : Bool) : InputCells :=
  ⟨0,0,1,1,0,0,0,0,0,0,0,if phase then 0 else v,if phase then v else 0,v,0,0,0,0,0,0⟩

private lemma idleForms (w : List Bool) :
    sigmoid (stackWeight w - 1) = 0 ∧ sigmoid (4 * stackWeight w - 5) = 0 ∧
    spike (stackWeight w - 1/4) = 0 := by
  have h := (stack_bounds w).2
  exact ⟨clip_below (by linarith), clip_below (by linarith), silent_lt _ (by linarith)⟩

private theorem ready_quiet (w : List Bool) (b : Bool) :
    unstack (readyInput (stackWeight w) b) = readyInput (stackWeight w) (!b) := by
  obtain ⟨h₁, h₂, h₃⟩ := idleForms w
  cases b <;> norm_num [unstack, inputTick, readyInput, sp_code, h₁, h₂, h₃]

private theorem finish_reverse (w : List Bool) (h : ℚ) (hh : h < 1) :
    unstack^[2] (reverseScan [] (stackWeight w) h) = readyInput (stackWeight w) true := by
  have a : sigmoid (4*h-5) = 0 := clip_below (by linarith)
  have b : sigmoid (h-1) = 0 := clip_below (by linarith)
  have d : spike (h-1/4) = 0 := silent_lt _ (by linarith)
  obtain ⟨h₁, h₂, h₃⟩ := idleForms w
  norm_num [Function.iterate_succ_apply', unstack, inputTick, reverseScan, revPhase,
    stackWeight, signalTop, hasBit, readyInput, sp_code, a, b, d, h₁, h₂, h₃]

/-- Drive Fig. 6 from all cells silent by successive bits, one end pulse, and `2|w|+3`
quiet steps. Return the entire twenty-cell state, without preloading a stack code.
Sources: https://doi.org/10.1371/journal.pone.0223451, Fig. 6;
https://doi.org/10.1371/journal.pone.0223451.s001, `aut2net.py`, `input_encoder_module`. -/
def inputFromWord (w : List Bool) : InputCells :=
  let s := w.foldl (fun t b => inputTick (if b then 0 else 1) (if b then 1 else 0) 0 0 t)
    ⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩
  (inputTick 0 0 0 0)^[2 * w.length + 3] (inputTick 0 0 1 0 s)

private lemma fold_send (w : List Bool) (s : InputCells) :
    w.foldl (fun t b => inputTick (if b then 0 else 1) (if b then 1 else 0) 0 0 t) s =
      sendBits w s := by
  induction w generalizing s with
  | nil => rfl
  | cons b w ih => cases b <;> exact ih _

private lemma fromWord_ready (w : List Bool) :
    inputFromWord w = readyInput (stackWeight w) true := by
  unfold inputFromWord
  rw [fold_send]
  change unstack^[2 * w.length + 3] (inputTick 0 0 1 0 (sendBits w (loading (stackWeight [])))) = _
  rw [send_bits, List.append_nil]
  have e : 2 * w.length + 3 = 2 + (2 * w.reverse.length + 1) := by simp; omega
  rw [e, Function.iterate_add_apply, Function.iterate_add_apply]
  change unstack^[2] (unstack^[2 * w.reverse.length] (unstack (inputTick 0 0 1 0 _))) = _
  rw [end_load]
  obtain ⟨h, hh, hr⟩ := reverse_scan w.reverse [] 0 (by norm_num)
  change unstack^[2] (unstack^[2 * w.reverse.length] (reverseScan w.reverse (stackWeight []) 0)) = _
  rw [hr, List.reverse_reverse, List.append_nil, finish_reverse w h hh]

/-- After loading any finite binary word from silence, cell 14 contains its base-four
code in the original reading order, including zero for the empty word.
Sources: https://doi.org/10.1371/journal.pone.0223451, Fig. 6 and “Stack encoding”;
https://doi.org/10.1371/journal.pone.0223451.s001, `aut2net.py`, `input_encoder_module`. -/
theorem inputFromWord_code (w : List Bool) : (inputFromWord w).c14 = stackWeight w := by
  rw [fromWord_ready]
  rfl

private def afterRequest (v : ℚ) (phase : Bool) := { readyInput v (!phase) with c15 := 1 }

private def readMiddle (v t : ℚ) : InputCells :=
  ⟨0,0,1,1,0,0,0,0,0,0,0,0,0,v,0,1,t,v,0,0⟩

private def readOutput (tail z o : ℚ) : InputCells :=
  ⟨0,0,1,1,0,0,0,0,0,0,0,tail,0,0,0,0,0,0,z,o⟩

private lemma read_start (w : List Bool) (phase : Bool) :
    inputTick 0 0 0 1 (readyInput (stackWeight w) phase) = afterRequest (stackWeight w) phase := by
  obtain ⟨h₁,h₂,h₃⟩ := idleForms w
  cases phase <;> norm_num [afterRequest, inputTick, readyInput, sp_code, h₁,h₂,h₃]

private lemma read_middle (w : List Bool) (phase : Bool) :
    unstack (afterRequest (stackWeight w) phase) = readMiddle (stackWeight w) (signalTop w) := by
  obtain ⟨h₁,_,h₃⟩ := idleForms w
  have ht : sigmoid (4 * stackWeight w + 3 - 5) = signalTop w := by
    rw [show 4 * stackWeight w + 3 - 5 = 4 * stackWeight w - 2 by ring, input_top]
  cases phase <;> norm_num [unstack, afterRequest, readyInput, inputTick, readMiddle,
    ht, h₁, h₃, sp_code]

private def zeroPort : List Bool → ℚ
  | false :: _ => 1
  | _ => 0

private lemma read_output (w : List Bool) :
    unstack (readMiddle (stackWeight w) (signalTop w)) =
      readOutput (stackWeight w.tail) (zeroPort w) (signalTop w) := by
  obtain ⟨h₁,h₂,h₃⟩ := idleForms w
  cases w with
  | nil => norm_num [unstack, inputTick, readMiddle, readOutput, zeroPort, stackWeight, signalTop,
      spike]
  | cons b w =>
    have hp : sigmoid (0 - 1 - 2 * bitVal b + 4 * stackWeight (b :: w)) = stackWeight w := by
      have e := (top_pop b w).2
      unfold popSignal at e
      rw [(top_pop b w).1] at e
      convert e using 2; unfold bitVal; ring
    have low : 1 ≤ stackWeight (false :: w) + 1 - 1/4 := by
      simp only [stackWeight, Bool.false_eq_true, ↓reduceIte]; linarith [(stack_bounds w).1]
    cases b <;> norm_num [unstack, inputTick, readMiddle, readOutput, zeroPort, signalTop,
      bitVal, h₁,h₂,h₃] at hp ⊢ <;> simp_all [spike]

private lemma settleOutput (w : List Bool) (z o : ℚ) :
    unstack (readOutput (stackWeight w) z o) = readyInput (stackWeight w) true := by
  norm_num [unstack, inputTick, readOutput, readyInput, sp_code]

private theorem read_cycle (w : List Bool) (phase : Bool) :
    let x := unstack^[2] (inputTick 0 0 0 1 (readyInput (stackWeight w) phase))
    x.c19 = zeroPort w ∧ x.c20 = signalTop w ∧
      unstack x = readyInput (stackWeight w.tail) true := by
  dsimp only
  rw [read_start, show (unstack^[2]) = fun s => unstack (unstack s) from rfl]
  dsimp only
  rw [read_middle, read_output]
  exact ⟨rfl, rfl, settleOutput _ _ _⟩

/-- One observed read cycle: assert the delayed read request, advance two more clock steps,
then read the two Boolean output lines. Return the actual four-step successor of the input cells.
Sources: https://doi.org/10.1371/journal.pone.0223451, Fig. 6;
https://doi.org/10.1371/journal.pone.0223451.s001, `aut2net.py`, `input_encoder_module`. -/
def readPorts (x : InputCells) : Option Bool × InputCells :=
  let y := (inputTick 0 0 0 0)^[2] (inputTick 0 0 0 1 x)
  (if y.c19 = 1 then some false else if y.c20 = 1 then some true else none, inputTick 0 0 0 0 y)

private theorem ports_ready (w : List Bool) (phase : Bool) :
    readPorts (readyInput (stackWeight w) phase) =
      (w.head?, readyInput (stackWeight w.tail) true) := by
  obtain ⟨h₀,h₁,hs⟩ := read_cycle w phase
  unfold readPorts
  unfold unstack at h₀ h₁ hs
  dsimp only
  rw [h₀,h₁,hs]
  cases w with
  | nil => norm_num [zeroPort, signalTop]
  | cons b w => cases b <;> norm_num [zeroPort, signalTop, bitVal]

/-- The network at an observation boundary retains the input-encoder cells, state-synapse
weight, and the complete counter circuits, one per counter.
Sources: https://doi.org/10.1371/journal.pone.0223451, Algorithm 1 and Figs. 6, 9, 11;
https://doi.org/10.1371/journal.pone.0223451.s001, `aut2net.py`. -/
structure Boundary (k : ℕ) where
  input : InputCells
  control : ℚ
  counts : Fin k → CounterCells

/-- Encode a machine configuration at a boundary at which the input copy circuit is in the
phase `b`, all counter cells are quiet and all their plastic synapses hold the counter codes.
Sources: https://doi.org/10.1371/journal.pone.0223451, Eqs. (5)–(8);
https://doi.org/10.1371/journal.pone.0223451.s001, `aut2net.py`. -/
def snapshot {m k : ℕ} (lo η : ℚ) (c : Config m k) (b : Bool) : Boundary k :=
  ⟨⟨0,0,1,1,0,0,0,0,0,0,0,if b then 0 else stackWeight c.unread,
    if b then stackWeight c.unread else 0,stackWeight c.unread,0,0,0,0,0,0⟩,
    lo + c.state.val * η, fun j => restingCounter (counterWeight (c.counters j))⟩

/-- Probe the `k` counter circuits by their test ports. Four clock steps later the nonzero
response enters the transition detector, together with the label and two state comparators.
Exactly matching, defined rows of the finite transition table are returned.
Sources: https://doi.org/10.1371/journal.pone.0223451, Algorithm 1, Figs. 9, 11, 13;
https://doi.org/10.1371/journal.pone.0223451.s001, `aut2net.py`. -/
def probeRows {m k : ℕ} (M : Machine m k) (lo η : ℚ) (s : Boundary k) (a : Option Bool) :=
  M.rows.filter fun r =>
    let v := lo + r.src.val * η
    decide (r.label = a ∧ threshold (1 - v + s.control) = true ∧
      threshold (1 + v - s.control) = true ∧ ∀ j,
        r.flags j = threshold
          (((counterTick 0 0 0)^[3] (counterTick 0 0 1 (s.counts j))).nonzeroOut))

private lemma probe_snapshot {m k : ℕ} (M : Machine m k) (lo η : ℚ) (hη : 0 < η)
    (c : Config m k) (b : Bool) (a : Option Bool) :
    probeRows M lo η (snapshot lo η c b) a = (lookup M c a).toList := by
  rw [← detectors_unique M lo η hη c a]
  unfold probeRows responds encode snapshot
  congr 1
  funext r
  apply decide_eq_decide.mpr
  have h (j : Fin k) : threshold (((counterTick 0 0 0)^[3]
      (counterTick 0 0 1 (restingCounter (counterWeight (c.counters j))))).nonzeroOut) =
        threshold (counterWeight (c.counters j) + 1/2) := by
    rw [(counterTick_test _).2.1, sense_count]
    cases c.counters j <;> norm_num [threshold]
  simp only [h]

/-- Fire one row selected by the detector bank: the state pulse train enters the corrected
chain and the counter cells receive one push or pop pulse and four silent steps, or stay quiet.
The input circuit is kept as supplied by its ε or regular phase.
Sources: https://doi.org/10.1371/journal.pone.0223451, Algorithm 1, Figs. 9–13;
https://doi.org/10.1371/journal.pone.0223451.s001, `aut2net.py`. -/
def driveRow {m k : ℕ} (lo hi η : ℚ) (s : Boundary k) (r : Row m k) (x : InputCells) : Boundary k :=
  ⟨x,stateTrain lo hi η (decide (r.src < r.dst)) (trainLength m r.src r.dst) s.control,
    fun j => match r.ops j with
    | .push => (counterTick 0 0 0)^[4] (counterTick 1 0 0 (s.counts j))
    | .pop => (counterTick 0 0 0)^[4] (counterTick 0 1 0 (s.counts j))
    | .stay => s.counts j⟩

private lemma drive_snapshot {m k : ℕ} {lo hi η : ℚ} (hη : 0 < η) (hh : lo + m * η ≤ hi)
    (c : Config m k) (r : Row m k) (hr : r.src = c.state) (b b' : Bool) (w : List Bool) :
    driveRow lo hi η (snapshot lo η c b) r (readyInput (stackWeight w) b') =
      snapshot lo η (move c r w) b' := by
  simp only [driveRow, snapshot, readyInput, move, ← hr]
  congr 1
  · exact stateTrain_spec (Nat.le_of_lt_succ r.src.isLt) (Nat.le_of_lt_succ r.dst.isLt) hη hh
  · funext j
    cases ho : r.ops j with
    | push => exact (counterTick_push_pop _).1
    | pop => exact (counterTick_push_pop _).2
    | stay => rfl

/-- One clock-block observation of the assembled module interfaces: probe ε first. On a
unique ε response drive that row; otherwise clock the input read cells, probe their bit, and
drive the unique regular row. Silence halts. The fixed idle slot of the input copy circuit
retains its stack with alternating phase. This is a composition of sampled module responses.
Sources: https://doi.org/10.1371/journal.pone.0223451, Algorithm 1, Eqs. (5)–(8);
https://doi.org/10.1371/journal.pone.0223451.s001, `aut2net.py`. -/
def blockStep {m k : ℕ} (M : Machine m k) (lo hi η : ℚ) (s : Boundary k) :
    Option (Option Bool × Boundary k) :=
  match probeRows M lo η s none with
  | [r] => some (none, driveRow lo hi η s r (inputTick 0 0 0 0 s.input))
  | _ => match readPorts s.input with
    | (none, _) => none
    | (some b, x) => match probeRows M lo η s (some b) with
      | [r] => some (some b, driveRow lo hi η s r x)
      | _ => none

private theorem block_snapshot {m k : ℕ} (M : Machine m k) {lo hi η : ℚ} (hη : 0 < η)
    (hh : lo + m * η ≤ hi) (c : Config m k) (phase : Bool) :
    blockStep M lo hi η (snapshot lo η c phase) = (machineStep M c).map fun p =>
      (p.1, snapshot lo η p.2 (if p.1.isSome then true else !phase)) := by
  have hx : (snapshot lo η c phase).input = readyInput (stackWeight c.unread) phase := rfl
  simp only [blockStep, machineStep, probe_snapshot M lo η hη, hx]
  cases he : lookup M c none with
  | some r =>
    change some (none, driveRow lo hi η (snapshot lo η c phase) r (unstack _)) = some (none, _)
    rw [ready_quiet, drive_snapshot hη hh c r (src_of_lookup he)]
    rfl
  | none =>
    simp only [Option.toList_none, ports_ready]
    cases hw : c.unread with
    | nil => rfl
    | cons b w =>
      simp only [List.head?_cons, List.tail_cons]
      cases hb : lookup M c (some b) with
      | none => rfl
      | some r =>
        change some (some b, driveRow lo hi η (snapshot lo η c phase) r _) = some (some b, _)
        rw [drive_snapshot hη hh c r (src_of_lookup hb)]
        rfl

/-- On input `w`, start at state zero with all counters zero and unread tape `w`.
Sources: https://doi.org/10.1371/journal.pone.0223451, Eq. (4);
https://doi.org/10.1371/journal.pone.0223451.s001, `aut2net.py`. -/
def initial (m k : ℕ) (w : List Bool) : Config m k := ⟨0,w,fun _ => 0⟩

/-- Start the network from silent input cells, transmitting `w` in order, with state synapse
at its lower bound and counter synapses zero. No counter or input-stack encoding is preloaded.
Sources: https://doi.org/10.1371/journal.pone.0223451, Algorithm 1, Eq. (5);
https://doi.org/10.1371/journal.pone.0223451.s001, `aut2net.py`. -/
def initialNetwork (k : ℕ) (lo : ℚ) (w : List Bool) : Boundary k :=
  ⟨inputFromWord w, lo, fun _ => restingCounter 0⟩

private theorem initial_snapshot (m k : ℕ) (lo η : ℚ) (w : List Bool) :
    initialNetwork k lo w = snapshot lo η (initial m k w) true := by
  simp [initialNetwork, initial, snapshot, fromWord_ready, readyInput, counterWeight_zero]

private theorem sample_snapshot {m k : ℕ} (M : Machine m k) {lo hi η : ℚ} (hη : 0 < η)
    (hh : lo + m * η ≤ hi) (w : List Bool) (i : ℕ) :
    ∃ b, sample (blockStep M lo hi η) (initialNetwork k lo w) i =
      (sample (machineStep M) (initial m k w) i).map (fun c => snapshot lo η c b) := by
  induction i with
  | zero => exact ⟨true, congrArg some (initial_snapshot m k lo η w)⟩
  | succ i ih =>
    obtain ⟨b, hb⟩ := ih
    simp only [sample, hb]
    cases hc : sample (machineStep M) (initial m k w) i with
    | none => exact ⟨b, rfl⟩
    | some c =>
      simp only [Option.map_some, Option.bind_some, block_snapshot M hη hh]
      cases ht : machineStep M c with
      | none => exact ⟨b, rfl⟩
      | some p => exact ⟨if p.1.isSome then true else !b, rfl⟩

/-- The externally observed state weight, unread-stack code in input cell 14 and counter
synapses at a network sample. The alternating internal copy phase is not observed.
Sources: https://doi.org/10.1371/journal.pone.0223451, Eqs. (5)–(8);
https://doi.org/10.1371/journal.pone.0223451.s001, `aut2net.py`. -/
def observe {k : ℕ} (s : Boundary k) : Registers k :=
  ⟨s.control,s.input.c14,fun j => (s.counts j).weight⟩

/-- For any deterministic binary machine, any input `w`, positive state spacing `η` and
`lo + mη ≤ hi`, all sampled configurations agree in state, unread input and every counter,
including the terminal sample. This holds for each natural index of an infinite run as well.
The simulation here is at the assembled module interfaces (`blockStep`).
Sources: https://doi.org/10.1371/journal.pone.0223451, Theorem 1, Eqs. (6) and (8);
https://doi.org/10.1371/journal.pone.0223451.s001, `aut2net.py`. -/
theorem blockConfigurations {m k : ℕ} (M : Machine m k) {lo hi η : ℚ} (hη : 0 < η)
    (hh : lo + m * η ≤ hi) (w : List Bool) (i : ℕ) :
    (sample (blockStep M lo hi η) (initialNetwork k lo w) i).map observe =
      (sample (machineStep M) (initial m k w) i).map (encode lo η) := by
  obtain ⟨b,h⟩ := sample_snapshot M hη hh w i
  rw [h]
  cases sample (machineStep M) (initial m k w) i <;> rfl

/-- At any reached machine sample `i` on word `w`, positive spacing `η` and `lo + mη ≤ hi`
ensure a network sample exists. Its next label is the same, including an executed ε; its next
step is absent exactly at a halt. No label is assigned to a halted run.
Sources: https://doi.org/10.1371/journal.pone.0223451, Theorem 1, corrected Eq. (7);
https://doi.org/10.1371/journal.pone.0223451.s001, `aut2net.py`. -/
theorem blockTransitions {m k : ℕ} (M : Machine m k) {lo hi η : ℚ} (hη : 0 < η)
    (hh : lo + m * η ≤ hi) (w : List Bool) (i : ℕ) (c : Config m k)
    (hc : sample (machineStep M) (initial m k w) i = some c) :
    ∃ s, sample (blockStep M lo hi η) (initialNetwork k lo w) i = some s ∧
      (blockStep M lo hi η s).map Prod.fst = (machineStep M c).map Prod.fst := by
  obtain ⟨b,h⟩ := sample_snapshot M hη hh w i
  refine ⟨snapshot lo η c b, by simpa only [hc, Option.map_some] using h, ?_⟩
  rw [block_snapshot M hη hh]
  cases machineStep M c <;> rfl

private theorem block_accept_snapshot {m k : ℕ} (M : Machine m k) {lo hi η : ℚ}
    (hη : 0 < η) (hh : lo + m * η ≤ hi) (c : Config m k) (b : Bool) :
    (blockStep M lo hi η (snapshot lo η c b) = none ∧ stackWeight c.unread = 0 ∧
      ∃ q, M.final q = true ∧ lo + c.state.val * η = lo + q.val * η) ↔ acceptingHalt M c := by
  rw [block_snapshot M hη hh]
  have he : stackWeight c.unread = 0 ↔ c.unread = [] := by
    cases c.unread with
    | nil => simp [stackWeight]
    | cons b w =>
      cases b <;> simp only [stackWeight, Bool.false_eq_true, ↓reduceIte, List.cons_ne_nil,
        iff_false] <;> linarith [(stack_bounds w).1]
  have hf : (∃ q, M.final q = true ∧ lo + c.state.val * η = lo + q.val * η) ↔
      M.final c.state = true := by
    simp only [add_right_inj, mul_left_inj' hη.ne', Nat.cast_inj]
    constructor
    · rintro ⟨q,hf,hq⟩
      exact (Fin.ext hq : c.state = q) ▸ hf
    · intro hf; exact ⟨c.state, hf, rfl⟩
  rw [he, hf, acceptingHalt]
  cases machineStep M c <;> simp

/-- For a deterministic binary machine, any input, positive state spacing `η` and
`lo + mη ≤ hi`, the network has a finite accepting run iff the counter machine does. Both
checks require a halted sample, a final state and an empty unread stack; neither requires a
fictitious terminal ε transition.
Sources: https://doi.org/10.1371/journal.pone.0223451, Corollary 1, corrected terminal test;
https://doi.org/10.1371/journal.pone.0223451.s001, `aut2net.py`. -/
theorem blockAccepts_iff {m k : ℕ} (M : Machine m k) {lo hi η : ℚ} (hη : 0 < η)
    (hh : lo + m * η ≤ hi) (w : List Bool) :
    (∃ i s, sample (blockStep M lo hi η) (initialNetwork k lo w) i = some s ∧
      blockStep M lo hi η s = none ∧ s.input.c14 = 0 ∧
      ∃ q, M.final q = true ∧ s.control = lo + q.val * η) ↔
    ∃ i c, sample (machineStep M) (initial m k w) i = some c ∧ acceptingHalt M c := by
  constructor
  · rintro ⟨i,s,hs,ha⟩
    obtain ⟨b,h⟩ := sample_snapshot M hη hh w i
    rw [hs] at h
    cases hc : sample (machineStep M) (initial m k w) i with
    | none => simp [hc] at h
    | some c =>
      simp only [hc, Option.map_some, Option.some.injEq] at h
      subst s
      exact ⟨i,c,hc,(block_accept_snapshot M hη hh c b).mp ha⟩
  · rintro ⟨i,c,hc,ha⟩
    obtain ⟨b,h⟩ := sample_snapshot M hη hh w i
    exact ⟨i,snapshot lo η c b, by simpa only [hc, Option.map_some] using h,
      (block_accept_snapshot M hη hh c b).mpr ha⟩

/-- State-module interface: Boolean presynaptic activation, analog postsynaptic activation,
and the rational plastic weight between them.
Sources: https://doi.org/10.1371/journal.pone.0223451, Fig. 9 and Eq. (2);
https://doi.org/10.1371/journal.pone.0223451.s001, `aut2net.py`. -/
structure StateCells where
  pre : ℚ
  post : ℚ
  weight : ℚ

/-- One synchronous state-cell tick with external synaptic sums `p,q`: update the Boolean
pre cell by the threshold, the analog post cell by the sigmoid of `q + w pre`, and the weight
by the floored old and new activations in Rule 1.
Sources: https://doi.org/10.1371/journal.pone.0223451, Figs. 8–10, Eqs. (1)–(2);
https://doi.org/10.1371/journal.pone.0223451.s001, `aut2net.py`. -/
def stateTick (lo hi η p q : ℚ) (s : StateCells) : StateCells :=
  let x := spike p
  let y := sigmoid (q + s.weight * s.pre)
  ⟨x,y,statePlasticity lo hi η s.weight s.pre s.post x y⟩

/-- Evaluate the Fig. 9 pulse chain from the entry cell to its end. Each triple contributes
external signals `(2,-2),(-2,2),(-2,-2)` on the increasing chain, and the first two signals
in reverse order on the decreasing chain. All three ticks use the synapse recurrence.
Sources: https://doi.org/10.1371/journal.pone.0223451, Fig. 9 and Algorithm 1, lines 27–31;
https://doi.org/10.1371/journal.pone.0223451.s001, `aut2net.py`. -/
def chainTicks (lo hi η : ℚ) (up : Bool) : ℕ → StateCells → StateCells
  | 0,s => s
  | d+1,s =>
      let a := if up then stateTick lo hi η 2 (-2) s else stateTick lo hi η (-2) 2 s
      let b := if up then stateTick lo hi η (-2) 2 a else stateTick lo hi η 2 (-2) a
      chainTicks lo hi η up d (stateTick lo hi η (-2) (-2) b)

private theorem clip_bounds {lo hi w : ℚ} (h : lo ≤ hi) :
    lo ≤ max lo (min hi w) ∧ max lo (min hi w) ≤ hi :=
  ⟨le_max_left _ _, max_le h (min_le_left _ _)⟩

private theorem chain_eval {lo hi η : ℚ} (h₀ : 0 < lo) (h₁ : hi < 1)
    (up : Bool) (d : ℕ) (w : ℚ) (hl : lo ≤ w) (ht : w ≤ hi) :
    chainTicks lo hi η up d ⟨0,0,w⟩ = ⟨0,0,stateTrain lo hi η up d w⟩ := by
  induction d generalizing w with
  | zero => rfl
  | succ d ih =>
    let v := if up then statePlasticity lo hi η w 1 0 0 1 else statePlasticity lo hi η w 0 1 1 0
    have hv : lo ≤ v ∧ v ≤ hi := by cases up <;> exact clip_bounds (hl.trans ht)
    suffices triple : (let a := if up then stateTick lo hi η 2 (-2) ⟨0,0,w⟩
          else stateTick lo hi η (-2) 2 ⟨0,0,w⟩
        let b := if up then stateTick lo hi η (-2) 2 a else stateTick lo hi η 2 (-2) a
        stateTick lo hi η (-2) (-2) b) = ⟨0,0,v⟩ by
      change chainTicks lo hi η up d _ = ⟨0,0,stateTrain lo hi η up d v⟩
      rw [triple, ih v hv.1 hv.2]
    have hw : max lo (min hi w) = w := by rw [min_eq_right ht, max_eq_right hl]
    have hkeep : max lo (min hi v) = v := by rw [min_eq_right hv.2, max_eq_right hv.1]
    have plus : sigmoid (2 + w) = 1 := by
      rw [sigmoid, min_eq_left (by linarith), max_eq_right (by norm_num)]
    have minus : sigmoid (-2 + v) = 0 := clip_below (by linarith [hv.2])
    have firstUp : stateTick lo hi η 2 (-2) ⟨0,0,w⟩ = ⟨1,0,w⟩ := by
      norm_num [stateTick, spike, sigmoid, statePlasticity, hw]
    have firstDown : stateTick lo hi η (-2) 2 ⟨0,0,w⟩ = ⟨0,1,w⟩ := by
      norm_num [stateTick, spike, sigmoid, statePlasticity, hw]
    cases up with
    | true =>
      have h₂ : stateTick lo hi η (-2) 2 ⟨1,0,w⟩ = ⟨0,1,v⟩ := by
        norm_num [stateTick, spike, plus, v]
      simp only [↓reduceIte, firstUp, h₂]
      norm_num [stateTick, spike, sigmoid, statePlasticity, hkeep]
    | false =>
      have h₂ : stateTick lo hi η 2 (-2) ⟨0,1,w⟩ = ⟨1,0,v⟩ := by
        norm_num [stateTick, sigmoid, spike, v]
      simp only [Bool.false_eq_true, ↓reduceIte, firstDown, h₂]
      norm_num [stateTick, spike, minus, statePlasticity, hkeep]

/-- With `0 < lo ≤ w ≤ hi < 1`, a read pulse into the state module exposes exactly `w`
at the analog post cell after two ticks; because its floor is zero, reading does not change
the weight. A third quiet tick returns both cells to silence.
Sources: https://doi.org/10.1371/journal.pone.0223451, Figs. 8–9, Eqs. (1)–(2);
https://doi.org/10.1371/journal.pone.0223451.s001, `aut2net.py`. -/
theorem stateRead {lo hi η w : ℚ} (h₀ : 0 < lo) (hl : lo ≤ w) (ht : w ≤ hi) (h₁ : hi < 1) :
    let s := stateTick lo hi η 0 0 (stateTick lo hi η 1 0 ⟨0,0,w⟩)
    s.post = w ∧ stateTick lo hi η 0 0 s = ⟨0,0,w⟩ := by
  have h : max lo (min hi w) = w := by rw [min_eq_right ht, max_eq_right hl]
  have hw : sigmoid w = w := clip_mid (by linarith) (by linarith)
  have hf : ⌊w⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by linarith, by linarith⟩
  norm_num [stateTick, spike, statePlasticity, hw, hf, h]

/-- The two state-comparison neurons and counter response lines feed a single threshold
neuron with equal rational weights `1/(k+2)`. Dividing the count of active afferents by the
length gives its potential. This function is used only on the nonempty list of `k+2` lines.
Sources: https://doi.org/10.1371/journal.pone.0223451, Fig. 13 and Algorithm 1, lines 40–46;
https://doi.org/10.1371/journal.pone.0223451.s001, `aut2net.py`. -/
def detectorOutput (lines : List Bool) : Bool := threshold ((lines.count true : ℚ) / lines.length)

private theorem detectorOutput_spec (lines : List Bool) (hn : 0 < lines.length) :
    detectorOutput lines = true ↔ ∀ b ∈ lines, b = true := by
  have pos : (0 : ℚ) < lines.length := Nat.cast_pos.mpr hn
  simp only [detectorOutput, threshold, decide_eq_true_eq, le_div_iff₀ pos,
    one_mul, Nat.cast_le]
  rw [show lines.length ≤ lines.count true ↔ lines.count true = lines.length from
    ⟨fun h => le_antisymm List.count_le_length h, fun h => h.ge⟩, List.count_eq_length]
  exact forall_congr' fun _ => forall_congr' fun _ => eq_comm

/-- Read the analog state output after its two-tick probe and the counter outputs after their
four-tick probes. For each defined row form both comparator neurons, with its received input
line either zero or one, and the selected zero/nonzero afferent of each counter; threshold
their weighted sum. Returns all rows whose detection neuron spikes.
Sources: https://doi.org/10.1371/journal.pone.0223451, Algorithm 1 and Fig. 13;
https://doi.org/10.1371/journal.pone.0223451.s001, `aut2net.py`. -/
def circuitProbe {m k : ℕ} (M : Machine m k) (lo hi η : ℚ) (s : Boundary k) (a : Option Bool) :=
  let x := (stateTick lo hi η 0 0 (stateTick lo hi η 1 0 ⟨0, 0, s.control⟩)).post
  M.rows.filter fun r =>
    let sel : ℚ := if r.label = a then 1 else 0
    let v := lo + r.src.val * η
    detectorOutput (threshold ((1-v)*sel + x) :: threshold ((1+v)*sel - x) :: List.ofFn fun j =>
      let ct := (counterTick 0 0 0)^[3] (counterTick 0 0 1 (s.counts j))
      threshold (if r.flags j then ct.nonzeroOut else ct.zeroOut))

private theorem circuitProbe_spec {m k : ℕ} (M : Machine m k) {lo hi η : ℚ}
    (h₀ : 0 < lo) (h₁ : hi < 1) (hη : 0 < η) (hh : lo + m * η ≤ hi)
    (c : Config m k) (phase : Bool) (a : Option Bool) :
    circuitProbe M lo hi η (snapshot lo η c phase) a =
      probeRows M lo η (snapshot lo η c phase) a := by
  let w := lo + c.state.val * η
  have hl : lo ≤ w := le_add_of_nonneg_right (by positivity)
  have ht : w ≤ hi := le_trans (by dsimp [w]; gcongr; exact Nat.le_of_lt_succ c.state.isLt) hh
  unfold circuitProbe probeRows
  dsimp only
  apply congrArg (fun f => M.rows.filter f)
  funext r
  let v := lo + r.src.val * η
  let cs (j : Fin k) := (counterTick 0 0 0)^[3] (counterTick 0 0 1
    (restingCounter (counterWeight (c.counters j))))
  change detectorOutput (_ :: _ :: _) = decide (_ ∧ _ ∧ _ ∧ _)
  apply Bool.eq_iff_iff.mpr
  rw [detectorOutput_spec _ (by simp)]
  simp only [List.mem_cons, List.mem_ofFn, forall_eq_or_imp, forall_exists_index,
    forall_apply_eq_imp_iff, decide_eq_true_eq]
  have read : (stateTick lo hi η 0 0 (stateTick lo hi η 1 0
      ⟨0,0,(snapshot lo η c phase).control⟩)).post = w := (stateRead h₀ hl ht h₁).1
  rw [read]
  have flags (j : Fin k) : threshold (if r.flags j then (cs j).nonzeroOut else (cs j).zeroOut) =
      true ↔ r.flags j = threshold (cs j).nonzeroOut := by
    have hz : (cs j).zeroOut = _ := (counterTick_test (c.counters j)).1
    have ho : (cs j).nonzeroOut = _ := (counterTick_test (c.counters j)).2.1
    rw [hz,ho]
    cases r.flags j <;> cases c.counters j <;> norm_num [threshold]
  have ctr : ∀ j, threshold (if r.flags j then (cs j).nonzeroOut else (cs j).zeroOut) = true ↔
      r.flags j = threshold (cs j).nonzeroOut := flags
  by_cases ha : r.label = a
  · simp only [ha, ↓reduceIte, mul_one, true_and]
    change (_ ∧ _ ∧ ∀ j,
      threshold (if r.flags j then (cs j).nonzeroOut else (cs j).zeroOut) = true) ↔ _
    simp only [ctr]
    rfl
  · simp only [ha, ↓reduceIte, mul_zero, zero_add, zero_sub, false_and, iff_false]
    intro h
    have hw : threshold w = false := decide_eq_false (by linarith : ¬1 ≤ w)
    simp_all

/-- The sampled physical update for a fired detector: apply the actual three-tick state-cell
recurrence along the addressed chain suffix and the corresponding counter-module clock ticks.
Sources: https://doi.org/10.1371/journal.pone.0223451, Algorithm 1, Figs. 9 and 11;
https://doi.org/10.1371/journal.pone.0223451.s001, `aut2net.py`. -/
def circuitDrive {m k : ℕ} (lo hi η : ℚ) (s : Boundary k) (r : Row m k) (x : InputCells) :=
  { driveRow lo hi η s r x with control :=
      (chainTicks lo hi η (decide (r.src < r.dst)) (trainLength m r.src r.dst)
        ⟨0, 0, s.control⟩).weight }

/-- The transient state of a transition probe: the input pulse and its four delayed labels,
the counter test port, the two state cells, the counter circuits, and the detector outputs.
An absent pulse differs from a pulse on the ε line. The first detector cell is the fourth delay.
Sources: https://doi.org/10.1371/journal.pone.0223451, Algorithm 1, Figs. 8, 9, 11, 13;
https://doi.org/10.1371/journal.pone.0223451.s001, `aut2net.py`. -/
structure ProbeFrame (m k : ℕ) where
  pulse : Option (Option Bool)
  d₁ : Option (Option Bool)
  d₂ : Option (Option Bool)
  d₃ : Option (Option Bool)
  d₄ : Option (Option Bool)
  test : ℚ
  state : StateCells
  counters : Fin k → CounterCells
  upper : Row m k → Bool
  lower : Row m k → Bool
  out : Row m k → Bool

/-- One parallel microstep of the probe: shift the input delays, test counters one tick after
the pulse, drive the state pre-cell from the second delay, compare the analog post-cell with
the fourth delay, and threshold the two comparator lines and `k` counter lines at the detector.
Sources: https://doi.org/10.1371/journal.pone.0223451, Algorithm 1, lines 15–23 and 40–46;
https://doi.org/10.1371/journal.pone.0223451.s001, `aut2net.py`. -/
def probeTick {m k : ℕ} (lo hi η : ℚ) (s : ProbeFrame m k) : ProbeFrame m k :=
  let select (r : Row m k) : ℚ := if s.d₄ = some r.label then 1 else 0
  ⟨none, s.pulse, s.d₁, s.d₂, s.d₃, if s.pulse.isSome then 1 else 0,
    stateTick lo hi η (if s.d₂.isSome then 1 else 0) 0 s.state,
    fun j => counterTick 0 0 s.test (s.counters j),
    fun r => threshold ((1 - (lo + r.src.val * η)) * select r + s.state.post),
    fun r => threshold ((1 + (lo + r.src.val * η)) * select r - s.state.post),
    fun r => detectorOutput (s.upper r :: s.lower r :: List.ofFn fun j =>
      threshold (if r.flags j then (s.counters j).nonzeroOut else (s.counters j).zeroOut))⟩

/-- From a quiet boundary, inject a pulse on either a regular or ε input-transmission line,
advance six synchronous probe ticks, then read every instantiated detector output.
Sources: https://doi.org/10.1371/journal.pone.0223451, Algorithm 1, Figs. 8, 11 and 13;
https://doi.org/10.1371/journal.pone.0223451.s001, `aut2net.py`. -/
def clockedProbe {m k : ℕ} (M : Machine m k) (lo hi η : ℚ) (x : Boundary k) (a : Option Bool) :=
  let s : ProbeFrame m k := ⟨some a, none, none, none, none, 0, ⟨0, 0, x.control⟩, x.counts,
    fun _ => false, fun _ => false, fun _ => false⟩
  M.rows.filter (((probeTick lo hi η)^[6] s).out)

private lemma state_quiet {lo hi η w : ℚ} (h₀ : lo ≤ w) (h₁ : w ≤ hi) :
    stateTick lo hi η 0 0 ⟨0, 0, w⟩ = ⟨0, 0, w⟩ := by
  norm_num [stateTick, statePlasticity, min_eq_right h₁, max_eq_right h₀]

private lemma counter_quiet (w : ℚ) : counterTick 0 0 0 (restingCounter w) = restingCounter w := by
  norm_num [counterTick, restingCounter, counterPlasticity]

private theorem clockedProbe_eq {m k : ℕ} (M : Machine m k) {lo hi η : ℚ} (hη : 0 < η)
    (hh : lo + m * η ≤ hi) (c : Config m k) (b : Bool) (a : Option Bool) :
    clockedProbe M lo hi η (snapshot lo η c b) a =
      circuitProbe M lo hi η (snapshot lo η c b) a := by
  have hl : lo ≤ lo + c.state.val * η := le_add_of_nonneg_right (by positivity)
  have ht : lo + c.state.val * η ≤ hi :=
    le_trans (by gcongr; exact Nat.le_of_lt_succ c.state.isLt) hh
  simp only [clockedProbe, circuitProbe, Function.iterate_succ_apply', Function.iterate_zero,
    id_eq, probeTick, snapshot, Option.isSome_some, Option.isSome_none, Bool.false_eq_true,
    ↓reduceIte, counter_quiet, state_quiet hl ht, Option.some.injEq]
  congr 1
  funext r
  by_cases h : a = r.label
  · simp only [h, ↓reduceIte]
  · simp only [h, Ne.symm h, ↓reduceIte]


/-- One sampled transition of the corrected circuit. The ε probe and, if necessary, the
input-read and regular probe are followed by the selected state and counter pulse trains.
The count returned is the occupied number of clock slots: 8 before an ε update, 18 before a
regular update, and then the longer of the state train or the five-tick counter response.
The actual interval may be padded with quiet ticks. Silence is distinct from executing ε.
Sources: https://doi.org/10.1371/journal.pone.0223451, Algorithm 1, Figs. 6–14 and Eqs. (5)–(8);
https://doi.org/10.1371/journal.pone.0223451.s001, `aut2net.py`. -/
def circuitBlock {m k : ℕ} (M : Machine m k) (lo hi η : ℚ) (s : Boundary k) :
    Option (Option Bool × Boundary k) × ℕ :=
  let update (a : Option Bool) (r : Row m k) x :=
    (some (a, circuitDrive lo hi η s r x),
      (if a.isSome then 18 else 8) + max 5 (3 * trainLength m r.src r.dst))
  match clockedProbe M lo hi η s none with
  | [r] => update none r (inputTick 0 0 0 0 s.input)
  | _ => match readPorts s.input with
    | (none, _) => (none, 11)
    | (some b, x) => match clockedProbe M lo hi η s (some b) with
      | [r] => update (some b) r x
      | _ => (none, 18)

private theorem drive_eq {m k : ℕ} {lo hi η : ℚ} (h₀ : 0 < lo) (h₁ : hi < 1) (hη : 0 < η)
    (hh : lo + m * η ≤ hi) (c : Config m k) (b : Bool) (r : Row m k) (x : InputCells) :
    circuitDrive lo hi η (snapshot lo η c b) r x = driveRow lo hi η (snapshot lo η c b) r x := by
  let w := lo + c.state.val * η
  have hl : lo ≤ w := le_add_of_nonneg_right (by positivity)
  have ht : w ≤ hi := le_trans (by dsimp [w]; gcongr; exact Nat.le_of_lt_succ c.state.isLt) hh
  have hc : (snapshot lo η c b).control = w := rfl
  simp only [circuitDrive, hc, chain_eval h₀ h₁ _ _ _ hl ht]
  rfl

private theorem circuit_eq {m k : ℕ} (M : Machine m k) {lo hi η : ℚ} (h₀ : 0 < lo) (h₁ : hi < 1)
    (hη : 0 < η) (hh : lo + m * η ≤ hi) (c : Config m k) (phase : Bool) :
    (circuitBlock M lo hi η (snapshot lo η c phase)).1 =
      blockStep M lo hi η (snapshot lo η c phase) := by
  simp only [circuitBlock, blockStep, clockedProbe_eq M hη hh, circuitProbe_spec M h₀ h₁ hη hh,
    drive_eq h₀ h₁ hη hh]
  split <;> try rfl
  split <;> try rfl
  split <;> rfl

private theorem train_bound (m i j : ℕ) : trainLength m i j ≤ m := by
  unfold trainLength triggerIndex
  omega

/-- For every machine with `m+1` states and every physical boundary configuration, the
occupied slots of a circuit block fit in `18 + max 5 (3m)` ticks, independent of input,
transition, counter contents and run length. The bound includes zero state distance and `m=0`.
Sources: https://doi.org/10.1371/journal.pone.0223451, Theorem 1, clock spacing and Figs. 6–14;
https://doi.org/10.1371/journal.pone.0223451.s001, `aut2net.py`. -/
theorem circuitBlock_bound {m k : ℕ} (M : Machine m k) (lo hi η : ℚ) (s : Boundary k) :
    (circuitBlock M lo hi η s).2 ≤ 18 + max 5 (3*m) := by
  unfold circuitBlock
  dsimp only
  have hb (r : Row m k) : max 5 (3 * trainLength m r.src r.dst) ≤ max 5 (3*m) := by
    gcongr
    exact train_bound _ _ _
  split
  · rename_i r _
    change 8 + max 5 (3 * trainLength m r.src r.dst) ≤ _
    have := hb r
    omega
  · split
    · change 11 ≤ _
      omega
    · split
      · rename_i r _
        exact Nat.add_le_add_left (hb r) 18
      · change 18 ≤ _
        omega

/-- Execute the partial successor of one sampled circuit block, dropping only its clock-cost
record and retaining the output label and all module states.
Sources: https://doi.org/10.1371/journal.pone.0223451, Algorithm 1 and Eq. (5);
https://doi.org/10.1371/journal.pone.0223451.s001, `aut2net.py`. -/
def circuitStep {m k : ℕ} (M : Machine m k) (lo hi η : ℚ) (s : Boundary k) :=
  (circuitBlock M lo hi η s).1

private theorem sample_circuit {m k : ℕ} (M : Machine m k) {lo hi η : ℚ} (h₀ : 0 < lo)
    (h₁ : hi < 1) (hη : 0 < η) (hh : lo + m * η ≤ hi) (w : List Bool) (i : ℕ) :
    sample (circuitStep M lo hi η) (initialNetwork k lo w) i =
      sample (blockStep M lo hi η) (initialNetwork k lo w) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [sample, ih]
    obtain ⟨b,h⟩ := sample_snapshot M hη hh w i
    rw [h]
    cases sample (machineStep M) (initial m k w) i with
    | none => rfl
    | some c => simp only [Option.map_some, Option.bind_some, circuitStep, circuit_eq M h₀ h₁ hη hh]

private theorem reached_eq {m k : ℕ} (M : Machine m k) {lo hi η : ℚ} (h₀ : 0 < lo)
    (h₁ : hi < 1) (hη : 0 < η) (hh : lo + m * η ≤ hi) (w : List Bool) (i : ℕ)
    (s : Boundary k) (hs : sample (blockStep M lo hi η) (initialNetwork k lo w) i = some s) :
    circuitStep M lo hi η s = blockStep M lo hi η s := by
  obtain ⟨b,h⟩ := sample_snapshot M hη hh w i
  rw [hs] at h
  cases hc : sample (machineStep M) (initial m k w) i with
  | none => simp [hc] at h
  | some c =>
    simp only [hc, Option.map_some, Option.some.injEq] at h
    subst s
    exact circuit_eq M h₀ h₁ hη hh c b

/-- For a deterministic binary machine, `0 < lo`, `hi < 1`, `0 < η`, and `lo + mη ≤ hi`,
the sampled synaptic circuit reproduces every reached configuration, including at a finite halt.
The circuit reports the same label on every executed transition, ε included, and reports no
transition at a halt. Each circuit block occupies at most the same positive number of slots
`18 + max 5 (3m)`, so successive machine steps may be scheduled at fixed clock intervals.
The input-loading period precedes these blocks and depends on the input length.
Sources: https://doi.org/10.1371/journal.pone.0223451, Algorithm 1, Theorem 1, Eqs. (6)–(8);
https://doi.org/10.1371/journal.pone.0223451.s001, `aut2net.py`. -/
theorem circuit_simulates {m k : ℕ} (M : Machine m k) {lo hi η : ℚ} (h₀ : 0 < lo)
    (h₁ : hi < 1) (hη : 0 < η) (hh : lo + m * η ≤ hi) (w : List Bool) :
    let f := circuitStep M lo hi η
    let s₀ := initialNetwork k lo w
    let run := sample (machineStep M) (initial m k w)
    (∀ i, (sample f s₀ i).map observe = (run i).map (encode lo η)) ∧
      (∀ i c, run i = some c → ∃ s, sample f s₀ i = some s ∧
        (f s).map Prod.fst = (machineStep M c).map Prod.fst) ∧
      (∀ s, (circuitBlock M lo hi η s).2 ≤ 18 + max 5 (3 * m)) := by
  dsimp only
  refine ⟨fun i => ?_, fun i c hc => ?_, circuitBlock_bound M lo hi η⟩
  · rw [sample_circuit M h₀ h₁ hη hh, blockConfigurations M hη hh]
  · obtain ⟨s,hs,ht⟩ := blockTransitions M hη hh w i c hc
    exact ⟨s, (sample_circuit M h₀ h₁ hη hh w i).trans hs, by
      rw [reached_eq M h₀ h₁ hη hh w i s hs]; exact ht⟩

/-- For a deterministic binary machine, `0 < lo`, `hi < 1`, `0 < η`, and `lo + mη ≤ hi`,
the sampled synaptic circuit accepts `w` iff the machine accepts `w`: there is a reached
halt, no unread input remains, and the state-synapse code belongs to a final state. In
particular a machine that consumes `0` and stops need not produce a terminal ε pulse.
This per-machine equivalence does not prove Corollary 1 about Turing-recognizable languages.
Sources: https://doi.org/10.1371/journal.pone.0223451, Theorem 1 and Corollary 1;
https://doi.org/10.1371/journal.pone.0223451.s001, `aut2net.py`. -/
theorem circuit_accepts_iff {m k : ℕ} (M : Machine m k) {lo hi η : ℚ} (h₀ : 0 < lo)
    (h₁ : hi < 1) (hη : 0 < η) (hh : lo + m * η ≤ hi) (w : List Bool) :
    (∃ i s, sample (circuitStep M lo hi η) (initialNetwork k lo w) i = some s ∧
      circuitStep M lo hi η s = none ∧ s.input.c14 = 0 ∧
      ∃ q, M.final q = true ∧ s.control = lo + q.val * η) ↔
    ∃ i c, sample (machineStep M) (initial m k w) i = some c ∧ acceptingHalt M c := by
  rw [← blockAccepts_iff M hη hh]
  simp only [sample_circuit M h₀ h₁ hη hh]
  constructor <;> rintro ⟨i,s,hs,ht,hw,hq⟩ <;> refine ⟨i,s,hs,?_,hw,hq⟩
  · simpa only [reached_eq M h₀ h₁ hη hh w i s hs] using ht
  · rw [reached_eq M h₀ h₁ hη hh w i s hs]; exact ht


/-- Every deterministic binary counter machine admits rational state codes strictly between
zero and one: use lower bound `1/4`, upper bound `3/4` and spacing `1/(4(m+1))` for `m+1` states.
On every input the corrected sampled network preserves every configuration (terminal included),
all labels on executed transitions and accepting halts. One input-independent budget suffices
for both regular and ε blocks. This is per-machine simulation, not the Turing-machine
language-class equivalence of Corollary 1; the latter is not formalized here.
Sources: https://doi.org/10.1371/journal.pone.0223451, Theorem 1, Eqs. (2)–(8), Algorithm 1;
https://doi.org/10.1371/journal.pone.0223451.s001, `aut2net.py`. -/
theorem exists_simulating_circuit {m k : ℕ} (M : Machine m k) :
    ∃ lo hi η : ℚ, 0 < lo ∧ lo < hi ∧ hi < 1 ∧ 0 < η ∧ lo + m * η ≤ hi ∧
      ∀ w : List Bool,
        let f := circuitStep M lo hi η
        let s₀ := initialNetwork k lo w
        let run := sample (machineStep M) (initial m k w)
        (∀ i, (sample f s₀ i).map observe = (run i).map (encode lo η)) ∧
          (∀ i c, run i = some c → ∃ s, sample f s₀ i = some s ∧
            (f s).map Prod.fst = (machineStep M c).map Prod.fst) ∧
          (∀ s, (circuitBlock M lo hi η s).2 ≤ 18 + max 5 (3 * m)) ∧
          ((∃ i s, sample f s₀ i = some s ∧ f s = none ∧ s.input.c14 = 0 ∧
            ∃ q, M.final q = true ∧ s.control = lo + q.val * η) ↔
            ∃ i c, run i = some c ∧ acceptingHalt M c) := by
  let η : ℚ := 1 / (4 * (m + 1))
  have hη : 0 < η := by dsimp [η]; positivity
  have bound : 1 / 4 + m * η ≤ (3 / 4 : ℚ) := by
    have hp : (0 : ℚ) < 4 * (m + 1) := by positivity
    have he : (m : ℚ) * η ≤ 1/2 := by
      dsimp [η]
      rw [mul_one_div, div_le_iff₀ hp]
      linarith [Nat.cast_nonneg (α := ℚ) m]
    linarith
  refine ⟨1/4, 3/4, η, by norm_num, by norm_num, by norm_num, hη, bound, ?_⟩
  intro w
  obtain ⟨hc,ht,hb⟩ := circuit_simulates M (by norm_num) (by norm_num) hη bound w
  exact ⟨hc, ht, hb, circuit_accepts_iff M (by norm_num) (by norm_num) hη bound w⟩

/-- A clock-budget computation either finishes with an output and unused ticks or fails
when its budget runs out. The clock accounts for synchronous neural updates, not Lean reduction.
Sources: https://doi.org/10.1371/journal.pone.0223451, Algorithm 1 and Theorem 1;
https://doi.org/10.1371/journal.pone.0223451.s001, `aut2net.py`. -/
abbrev Timed (α : Type) := ℕ → Option (α × ℕ)

/-- Read an already available wire or register: return its value and leave the budget unchanged.
Sources: https://doi.org/10.1371/journal.pone.0223451, Algorithm 1 and Theorem 1;
https://doi.org/10.1371/journal.pone.0223451.s001, `aut2net.py`. -/
def wire {α : Type} (a : α) : Timed α := fun n => some (a, n)

/-- One synchronous tick computes `f x` and consumes one tick; it fails on zero budget.
Sources: https://doi.org/10.1371/journal.pone.0223451, Algorithm 1 and Theorem 1;
https://doi.org/10.1371/journal.pone.0223451.s001, `aut2net.py`. -/
def tick {α β : Type} (f : α → β) (x : α) : Timed β
  | 0 => none
  | n + 1 => some (f x, n)

/-- Compose dependent clocked stages using only the unused ticks of the preceding stage.
Sources: https://doi.org/10.1371/journal.pone.0223451, Algorithm 1 and Theorem 1;
https://doi.org/10.1371/journal.pone.0223451.s001, `aut2net.py`. -/
def serial {α β : Type} (p : Timed α) (q : α → Timed β) : Timed β :=
  fun n => (p n).bind fun x => q x.1 x.2

/-- Run disjoint synchronous subcircuits on the same budget: both must finish, and the
longer branch determines the remaining budget.
Sources: https://doi.org/10.1371/journal.pone.0223451, Algorithm 1 and Theorem 1;
https://doi.org/10.1371/journal.pone.0223451.s001, `aut2net.py`. -/
def parallel {α β : Type} (p : Timed α) (q : Timed β) : Timed (α × β) :=
  fun n => do
    let (x, i) ← p n
    let (y, j) ← q n
    return ((x, y), min i j)

/-- Advance a synchronous update `f` exactly `t` times with one charged tick per advance.
Sources: https://doi.org/10.1371/journal.pone.0223451, Algorithm 1 and Theorem 1;
https://doi.org/10.1371/journal.pone.0223451.s001, `aut2net.py`. -/
def ticks {α : Type} (f : α → α) : ℕ → α → Timed α
  | 0, x => wire x
  | n + 1, x => serial (tick f x) (ticks f n)

private def Runs {α : Type} (p : Timed α) (v : α) (t : ℕ) :=
  ∀ n, p (t + n) = some (v, n)

private theorem runs_wire {α : Type} (a : α) : Runs (wire a) a 0 := by simp [Runs, wire]

private theorem runs_tick {α β : Type} (f : α → β) (x : α) : Runs (tick f x) (f x) 1 := by
  intro n; rw [Nat.add_comm]; rfl

private theorem runs_serial {α β : Type} {p : Timed α} {q : α → Timed β} {x y i j}
    (hp : Runs p x i) (hq : Runs (q x) y j) : Runs (serial p q) y (i + j) := by
  intro n
  unfold serial
  rw [Nat.add_assoc, hp (j+n)]
  exact hq n

private theorem runs_parallel {α β : Type} {p : Timed α} {q : Timed β} {x y i j}
    (hp : Runs p x i) (hq : Runs q y j) : Runs (parallel p q) (x, y) (max i j) := by
  intro n
  have pp := hp (max i j + n - i)
  have qq := hq (max i j + n - j)
  rw [show i + (max i j + n - i) = max i j + n by omega] at pp
  rw [show j + (max i j + n - j) = max i j + n by omega] at qq
  unfold parallel
  rw [pp, qq]
  change some ((x,y), min (max i j + n - i) (max i j + n - j)) = some ((x,y), n)
  rw [show min (max i j + n - i) (max i j + n - j) = n by omega]

private theorem runs_ticks {α : Type} (f : α → α) (t : ℕ) (x : α) :
    Runs (ticks f t x) (f^[t] x) t := by
  induction t generalizing x with
  | zero => exact runs_wire x
  | succ t ih =>
    simpa only [ticks, Function.iterate_succ_apply, Nat.add_comm 1 t] using
      runs_serial (runs_tick f x) (ih (f x))

/-- Execute the state-chain triples with an actual charged tick for each pair of driving
weights. A triple ends with a quieting `(-2,-2)` pulse. The remaining depth is the corrected
chain suffix, not an unbounded counter value.
Sources: https://doi.org/10.1371/journal.pone.0223451, Fig. 9 and Algorithm 1, lines 27–31;
https://doi.org/10.1371/journal.pone.0223451.s001, `aut2net.py`. -/
def timedChain (lo hi η : ℚ) (up : Bool) : ℕ → StateCells → Timed StateCells
  | 0, s => wire s
  | d+1, s => serial (tick (if up then stateTick lo hi η 2 (-2) else stateTick lo hi η (-2) 2) s)
      fun a => serial (tick (if up then stateTick lo hi η (-2) 2 else stateTick lo hi η 2 (-2)) a)
      fun b => serial (tick (stateTick lo hi η (-2) (-2)) b) (timedChain lo hi η up d)

private theorem runs_chain (lo hi η : ℚ) (up : Bool) (d : ℕ) (s : StateCells) :
    Runs (timedChain lo hi η up d s) (chainTicks lo hi η up d s) (3 * d) := by
  induction d generalizing s with
  | zero => exact runs_wire s
  | succ d ih =>
    rw [show 3 * (d + 1) = 1 + (1 + (1 + 3*d)) by omega]
    cases up <;> apply runs_serial (runs_tick _ _) <;> apply runs_serial (runs_tick _ _) <;>
      apply runs_serial (runs_tick _ _) <;> exact ih _

/-- Start the probe on the selected input lane, then charge six parallel ticks for the
transmission, state, detector and counter cells before reading which rows fired.
Sources: https://doi.org/10.1371/journal.pone.0223451, Figs. 8–13;
https://doi.org/10.1371/journal.pone.0223451.s001, `aut2net.py`. -/
def timedProbe {m k : ℕ} (M : Machine m k) (lo hi η : ℚ) (x : Boundary k) (a : Option Bool) :=
  let s : ProbeFrame m k := ⟨some a, none, none, none, none, 0, ⟨0, 0, x.control⟩, x.counts,
    fun _ => false, fun _ => false, fun _ => false⟩
  serial (ticks (probeTick lo hi η) 6 s) fun t => wire (M.rows.filter t.out)

private theorem runs_probe {m k : ℕ} (M : Machine m k) (lo hi η : ℚ)
    (x : Boundary k) (a : Option Bool) :
    Runs (timedProbe M lo hi η x a) (clockedProbe M lo hi η x a) 6 :=
  by
    unfold timedProbe clockedProbe
    dsimp only
    apply runs_serial (runs_ticks _ 6 _) (j := 0)
    exact runs_wire _

/-- Charge the four input-module ticks of a regular read: assert the request, advance two
steps to the readout lines, then advance to the settled next input state.
Sources: https://doi.org/10.1371/journal.pone.0223451, Fig. 6;
https://doi.org/10.1371/journal.pone.0223451.s001, `aut2net.py`. -/
def timedRead (x : InputCells) : Timed (Option Bool × InputCells) :=
  serial (tick (inputTick 0 0 0 1) x) fun a => serial (ticks (inputTick 0 0 0 0) 2 a) fun y =>
  serial (tick (inputTick 0 0 0 0) y) fun z =>
    wire (if y.c19 = 1 then some false else if y.c20 = 1 then some true else none, z)

private theorem runs_read (x : InputCells) : Runs (timedRead x) (readPorts x) 4 := by
  unfold timedRead readPorts
  apply runs_serial (runs_tick _ _) (j := 3)
  apply runs_serial (runs_ticks _ 2 _) (j := 1)
  apply runs_serial (runs_tick _ _) (j := 0)
  exact runs_wire _

/-- Clock all `k` counter modules in parallel. On the first tick each receives the push, pop,
or quiet port specified by its row; the next four ticks deliver zero to all ports.
Sources: https://doi.org/10.1371/journal.pone.0223451, Fig. 11, Algorithm 1, lines 32–38;
https://doi.org/10.1371/journal.pone.0223451.s001, `aut2net.py`. -/
def timedCounters {m k : ℕ} (r : Row m k) (v : Fin k → CounterCells) :=
  let first (j : Fin k) := match r.ops j with
    | .push => counterTick 1 0 0 (v j)
    | .pop => counterTick 0 1 0 (v j)
    | .stay => counterTick 0 0 0 (v j)
  serial (tick (fun () => first) ()) (ticks (fun f j => counterTick 0 0 0 (f j)) 4)

private theorem runs_counters {m k : ℕ} (r : Row m k) (lo hi η : ℚ) (c : Config m k) (p : Bool)
    (x : InputCells) : Runs (timedCounters r (snapshot lo η c p).counts)
      (driveRow lo hi η (snapshot lo η c p) r x).counts 5 := by
  unfold timedCounters
  apply (show ∀ v, v = _ → Runs _ v 5 from fun v hv => hv ▸ runs_serial
    (runs_tick _ _) (runs_ticks _ 4 _))
  funext j
  cases h : r.ops j <;>
    simp [driveRow, snapshot, Function.iterate_succ_apply', h, counter_quiet]

/-- Clock the state chain in parallel with the counter port bank and retain their actual
outputs together with the current input cells. A longer state train does not add time to the
counter update or vice versa.
Sources: https://doi.org/10.1371/journal.pone.0223451, Algorithm 1, Figs. 9 and 11;
https://doi.org/10.1371/journal.pone.0223451.s001, `aut2net.py`. -/
def timedDrive {m k : ℕ} (lo hi η : ℚ) (s : Boundary k) (r : Row m k) (x : InputCells) :=
  serial (parallel
    (timedChain lo hi η (decide (r.src < r.dst)) (trainLength m r.src r.dst) ⟨0, 0, s.control⟩)
    (timedCounters r s.counts)) fun p => wire (⟨x, p.1.weight, p.2⟩ : Boundary k)

private theorem runs_drive {m k : ℕ} (lo hi η : ℚ) (c : Config m k) (phase : Bool) (r : Row m k)
    (x : InputCells) : Runs (timedDrive lo hi η (snapshot lo η c phase) r x)
      (circuitDrive lo hi η (snapshot lo η c phase) r x)
      (max 5 (3 * trainLength m r.src r.dst)) := by
  rw [max_comm]
  unfold timedDrive circuitDrive
  apply runs_serial (runs_parallel (runs_chain _ _ _ _ _ _) (runs_counters r lo hi η c phase x))
    (j := 0)
  exact runs_wire _

/-- Budgeted execution of a tic block: one input-transmission tick, a six-tick ε probe, and
on a miss four readout ticks and a six-tick regular probe. A fired detector drives the state and
counter ports on the next tick. No detection returns a halt, not an executed ε transition.
All neural computations consume budget where the corresponding circuit updates occur.
Sources: https://doi.org/10.1371/journal.pone.0223451, Algorithm 1, Figs. 6–14;
https://doi.org/10.1371/journal.pone.0223451.s001, `aut2net.py`. -/
def timedBlock {m k : ℕ} (M : Machine m k) (lo hi η : ℚ) (s : Boundary k) :
    Timed (Option (Option Bool × Boundary k)) :=
  let finish (a : Option Bool) (r : Row m k) (x : InputCells) :=
    serial (timedDrive lo hi η s r x) fun y => wire (some (a,y))
  serial (tick id s) fun start => serial (timedProbe M lo hi η start none) fun eps =>
    match eps with
    | [r] => serial (tick (inputTick 0 0 0 0) start.input) (finish none r)
    | _ => serial (timedRead start.input) fun z => match z.1 with
      | none => wire none
      | some b => serial (timedProbe M lo hi η start (some b)) fun rows =>
        serial (tick id z.2) fun x => match rows with
          | [r] => finish (some b) r x
          | _ => wire none


private theorem eval_runs {α : Type} {p : Timed α} {x : α} {t : ℕ} (hp : Runs p x t)
    (n : ℕ) (hn : t ≤ n) : p n = some (x, n-t) := by
  have h := hp (n-t)
  rwa [show t + (n-t) = n by omega] at h

private theorem budget_snapshot {m k : ℕ} (M : Machine m k) {lo hi η : ℚ} (h₀ : 0 < lo)
    (h₁ : hi < 1) (hη : 0 < η) (hh : lo + m * η ≤ hi) (c : Config m k) (phase : Bool) :
    let s := snapshot lo η c phase
    let n := 18 + max 5 (3*m)
    timedBlock M lo hi η s n =
      some ((circuitBlock M lo hi η s).1, n - (circuitBlock M lo hi η s).2) := by
  let s := snapshot lo η c phase
  let n := 18 + max 5 (3*m)
  change timedBlock M lo hi η s n =
    some ((circuitBlock M lo hi η s).1, n - (circuitBlock M lo hi η s).2)
  have cap (r : Row m k) : 18 + max 5 (3 * trainLength m r.src r.dst) ≤ n := by
    dsimp [n]; gcongr; exact train_bound _ _ _
  have hn : 23 ≤ n := by dsimp [n]; omega
  have query (a : Option Bool) : clockedProbe M lo hi η s a = (lookup M c a).toList :=
    (clockedProbe_eq M hη hh c phase a).trans
      ((circuitProbe_spec M h₀ h₁ hη hh c phase a).trans (probe_snapshot M lo η hη c phase a))
  have ep (a : Option Bool) (N : ℕ) (hc : 6 ≤ N) := eval_runs (runs_probe M lo hi η s a) N hc
  have er (N : ℕ) (hc : 4 ≤ N) := eval_runs (runs_read s.input) N hc
  have ed (r : Row m k) (x : InputCells) (N : ℕ) (hc : max 5 (3 * trainLength m r.src r.dst) ≤ N) :
      timedDrive lo hi η s r x N = some (circuitDrive lo hi η s r x,
        N - max 5 (3 * trainLength m r.src r.dst)) :=
          eval_runs (runs_drive lo hi η c phase r x) N hc
  have et {α β : Type} (f : α → β) (v : α) (N : ℕ) (hc : 1 ≤ N) := eval_runs (runs_tick f v) N hc
  unfold timedBlock circuitBlock
  cases he : lookup M c none with
  | some r =>
    have hc := cap r
    simp (disch := omega) [serial, wire, et, ep, query, he, ed, Nat.sub_sub]
  | none =>
    obtain ⟨a,x,hx⟩ : ∃ a x, readPorts s.input = (a,x) := ⟨_,_,rfl⟩
    cases a with
    | none => simp (disch := omega) [serial, wire, et, ep, query, he, er, hx, Nat.sub_sub]
    | some b =>
      cases hb : lookup M c (some b) with
      | none => simp (disch := omega) [serial, wire, et, ep, query, he, er, hx, hb, Nat.sub_sub]
      | some r =>
        have hc := cap r
        simp (disch := omega) [serial, wire, et, ep, query, he, er, hx, hb, ed, Nat.sub_sub]

/-- At the same transition count on a binary word, under `0 < lo`, `hi < 1`, positive
spacing and `lo + mη ≤ hi`, the circuit reaches a halted configuration iff the machine does.
This condition also covers a halt with unread input and is independent of acceptance.
Sources: https://doi.org/10.1371/journal.pone.0223451, Theorem 1, Eqs. (4)–(8);
https://doi.org/10.1371/journal.pone.0223451.s001, `aut2net.py`. -/
theorem circuit_halts_iff {m k : ℕ} (M : Machine m k) {lo hi η : ℚ} (h₀ : 0 < lo)
    (h₁ : hi < 1) (hη : 0 < η) (hh : lo + m * η ≤ hi) (w : List Bool) (i : ℕ) :
    (∃ s, sample (circuitStep M lo hi η) (initialNetwork k lo w) i = some s ∧
      circuitStep M lo hi η s = none) ↔
    ∃ c, sample (machineStep M) (initial m k w) i = some c ∧ machineStep M c = none := by
  rw [sample_circuit M h₀ h₁ hη hh]
  obtain ⟨b,h⟩ := sample_snapshot M hη hh w i
  rw [h]
  cases hc : sample (machineStep M) (initial m k w) i with
  | none => simp
  | some c =>
    simp only [Option.map_some, Option.some.injEq, exists_eq_left']
    rw [circuitStep, circuit_eq M h₀ h₁ hη hh, block_snapshot M hη hh]
    cases machineStep M c <;> simp

/-- A synchronous state during a quiet interval consists of the entire input circuit and
the full transmission, detector, state, and counter frame. The captured transition label is
not fed into any neuron.
Sources: https://doi.org/10.1371/journal.pone.0223451, Figs. 6 and 8–13;
https://doi.org/10.1371/journal.pone.0223451.s001, `aut2net.py`. -/
structure QuietFrame (m k : ℕ) where
  input : InputCells
  probe : ProbeFrame m k

/-- Embed a settled boundary in the quiet circuit: no transmission pulses or detector
outputs, silent state pre/post cells, and exactly the input, counter cells and weights stored
at that boundary.
Sources: https://doi.org/10.1371/journal.pone.0223451, Figs. 6 and 8–13;
https://doi.org/10.1371/journal.pone.0223451.s001, `aut2net.py`. -/
def quietStart {k : ℕ} (m : ℕ) (s : Boundary k) : QuietFrame m k :=
  ⟨s.input, ⟨none, none, none, none, none, 0, ⟨0, 0, s.control⟩, s.counts,
    fun _ => false, fun _ => false, fun _ => false⟩⟩

/-- One quiet clock tick applies Fig. 6 with all external inputs zero and clocks the whole
probe in parallel, including its delay lines, state pair, counter synapses and detector cells.
It does not hold the copy cells fixed or synthesize a new label.
Sources: https://doi.org/10.1371/journal.pone.0223451, Figs. 6 and 8–13;
https://doi.org/10.1371/journal.pone.0223451.s001, `aut2net.py`. -/
def idleTick {m k : ℕ} (lo hi η : ℚ) (s : QuietFrame m k) : QuietFrame m k :=
  ⟨inputTick 0 0 0 0 s.input, probeTick lo hi η s.probe⟩

/-- Project a quiet frame back to its boundary input circuit, state weight and counter
circuits. Transmission and detector lines are not observations of the stored counters.
Sources: https://doi.org/10.1371/journal.pone.0223451, Eqs. (5)–(8);
https://doi.org/10.1371/journal.pone.0223451.s001, `aut2net.py`. -/
def quietBoundary {m k : ℕ} (s : QuietFrame m k) : Boundary k :=
  ⟨s.input, s.probe.state.weight, s.probe.counters⟩

private theorem idle_once {m k : ℕ} {lo hi η : ℚ} (hη : 0 < η) (hh : lo + m * η ≤ hi)
    (c : Config m k) (b : Bool) :
    idleTick lo hi η (quietStart m (snapshot lo η c b)) = quietStart m (snapshot lo η c (!b)) := by
  let v := lo + c.state.val * η
  have hl : lo ≤ v := le_add_of_nonneg_right (by positivity)
  have ht : v ≤ hi := le_trans (by dsimp [v]; gcongr; exact Nat.le_of_lt_succ c.state.isLt) hh
  have hx : ∀ b, (snapshot lo η c b).input = readyInput (stackWeight c.unread) b := fun _ => rfl
  have noOut (z : List Bool) : detectorOutput (false :: false :: z) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have hbad := (detectorOutput_spec (false :: false :: z) (by simp)).mp h false (by simp)
    contradiction
  unfold idleTick quietStart
  rw [hx, hx, show inputTick 0 0 0 0 = unstack from rfl, ready_quiet]
  norm_num [probeTick, snapshot, state_quiet (w := lo + c.state.val * η) hl ht, counter_quiet,
    threshold, noOut]

private theorem idle_many {m k : ℕ} {lo hi η : ℚ} (hη : 0 < η) (hh : lo + m * η ≤ hi)
    (c : Config m k) (b : Bool) (n : ℕ) :
    (idleTick lo hi η)^[n] (quietStart m (snapshot lo η c b)) =
      quietStart m (snapshot lo η c (Bool.not^[n] b)) := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, idle_once hη hh, ih, Function.iterate_succ_apply]

/-- Update the copy cells throughout the occupied slots, concurrently with all other active
modules. An ε response inhibits the read request and all slots are quiet input ticks. Otherwise
clock the seven delay slots, the four read slots (including the request), and all remaining
quiet input slots. `occupied` is the measured active duration, at least eleven on a read.
Sources: https://doi.org/10.1371/journal.pone.0223451, Fig. 6 and Algorithm 1, lines 12–14, 24–26;
https://doi.org/10.1371/journal.pone.0223451.s001, `aut2net.py`. -/
def clockInputDuring (epsilon : Bool) (occupied : ℕ) (x : InputCells) : InputCells :=
  let quiet := inputTick 0 0 0 0
  if epsilon then quiet^[occupied] x else
    quiet^[occupied - 11] (readPorts (quiet^[7] x)).2

private lemma quiet_input_many (w : List Bool) (phase : Bool) (n : ℕ) :
    (inputTick 0 0 0 0)^[n] (readyInput (stackWeight w) phase) =
      readyInput (stackWeight w) (Bool.not^[n] phase) := by
  induction n generalizing phase with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, show inputTick 0 0 0 0 = unstack from rfl, ready_quiet]
    exact ih (!phase)

private lemma copy_eps (w : List Bool) (b : Bool) (used : ℕ) :
    clockInputDuring true used (readyInput (stackWeight w) b) =
      readyInput (stackWeight w) (Bool.not^[used] b) := quiet_input_many _ _ _

private lemma copy_read (w : List Bool) (b : Bool) (used : ℕ) :
    clockInputDuring false used (readyInput (stackWeight w) b) =
      readyInput (stackWeight w.tail) (Bool.not^[used-11] true) := by
  simp only [clockInputDuring, Bool.false_eq_true, ↓reduceIte, quiet_input_many, ports_ready]

/-- Advance the state pair with the indicated signed drive, also retaining its *old* post-cell
activation. That old value feeds the state comparators on this same synchronous tick.
Sources: https://doi.org/10.1371/journal.pone.0223451, Eqs. (1)–(2), Figs. 9 and 13;
https://doi.org/10.1371/journal.pone.0223451.s001, `aut2net.py`. -/
def tappedTick (lo hi η p q : ℚ) (z : StateCells × ℚ) : StateCells × ℚ :=
  (stateTick lo hi η p q z.1, z.1.post)

/-- Clock the corrected state-chain suffix retaining the post-cell signal seen by the
comparators on the final tick. Each triple uses the same signed drives as `chainTicks`.
Sources: https://doi.org/10.1371/journal.pone.0223451, Fig. 9, Algorithm 1, lines 27–31;
https://doi.org/10.1371/journal.pone.0223451.s001, `aut2net.py`. -/
def tappedChain (lo hi η : ℚ) (up : Bool) : ℕ → StateCells × ℚ → StateCells × ℚ
  | 0, z => z
  | d+1, z =>
    let a := if up then tappedTick lo hi η 2 (-2) z else tappedTick lo hi η (-2) 2 z
    let b := if up then tappedTick lo hi η (-2) 2 a else tappedTick lo hi η 2 (-2) a
    tappedChain lo hi η up d (tappedTick lo hi η (-2) (-2) b)

private lemma tappedChain_fst (lo hi η : ℚ) (up : Bool) (d : ℕ) (z : StateCells × ℚ) :
    (tappedChain lo hi η up d z).1 = chainTicks lo hi η up d z.1 := by
  induction d generalizing z with
  | zero => rfl
  | succ d ih => cases up <;> simp [tappedChain, chainTicks, ih, tappedTick]

/-- During the update of a fired row, run the selected state-chain suffix from rest and
clock the state pair quietly if the simultaneous five-tick counter path lasts longer. Return
the final state pair and the post-cell activation actually presented to the comparators on
the last tick, not the post-cell activation *after* that tick.
Sources: https://doi.org/10.1371/journal.pone.0223451, Figs. 9, 11 and 13, Algorithm 1;
https://doi.org/10.1371/journal.pone.0223451.s001, `aut2net.py`. -/
def driveTap {m k : ℕ} (lo hi η : ℚ) (w : ℚ) (r : Row m k) : StateCells × ℚ :=
  let d := trainLength m r.src r.dst
  let z := tappedChain lo hi η (decide (r.src < r.dst)) d (⟨0, 0, w⟩, 0)
  (tappedTick lo hi η 0 0)^[5 - 3*d] z

private lemma tap_nonneg (lo hi η p q : ℚ) (z : StateCells × ℚ) (hz : 0 ≤ z.1.post) :
    0 ≤ (tappedTick lo hi η p q z).1.post ∧ 0 ≤ (tappedTick lo hi η p q z).2 :=
  ⟨le_max_left _ _, hz⟩

private lemma driveTap_nonneg {m k : ℕ} (lo hi η w : ℚ) (r : Row m k) :
    0 ≤ (driveTap lo hi η w r).2 := by
  let good (z : StateCells × ℚ) := 0 ≤ z.1.post ∧ 0 ≤ z.2
  have chain (up : Bool) (n : ℕ) (z : StateCells × ℚ) (hz : good z) :
      good (tappedChain lo hi η up n z) := by
    induction n generalizing z with
    | zero => exact hz
    | succ n ih =>
      cases up <;> apply ih <;> apply tap_nonneg <;> exact le_max_left _ _
  have quiet (n : ℕ) (z : StateCells × ℚ) (hz : good z) :
      good ((tappedTick lo hi η 0 0)^[n] z) := by
    induction n generalizing z with
    | zero => exact hz
    | succ n ih => rw [Function.iterate_succ_apply]; exact ih _ (tap_nonneg _ _ _ _ _ _ hz.1)
  exact (quiet _ _ (chain _ _ (⟨0, 0, w⟩, 0) ⟨le_rfl, le_rfl⟩)).2

/-- Recover the registered analog comparator input from the fired transition row and its
synchronous drive. With no fired row there was no state-update pulse. During the state train
the symbol-delay line is silent, so the two raw gate inputs are `post` and `-post`.
Sources: https://doi.org/10.1371/journal.pone.0223451, Algorithm 1 and Figs. 9, 13;
https://doi.org/10.1371/journal.pone.0223451.s001, `aut2net.py`. -/
def residualPost {m k : ℕ} (M : Machine m k) (lo hi η : ℚ) (s : Boundary k) :
    Option (Option Bool) → ℚ
  | none => 0
  | some a => match clockedProbe M lo hi η s a with
    | [r] => (driveTap lo hi η s.control r).2
    | _ => 0

private lemma residualPost_nonneg {m k : ℕ} (M : Machine m k) (lo hi η : ℚ) (s : Boundary k)
    (a : Option (Option Bool)) : 0 ≤ residualPost M lo hi η s a := by
  cases a with
  | none => exact le_rfl
  | some a =>
    cases he : clockedProbe M lo hi η s a with
    | nil => simp [residualPost, he]
    | cons r rs =>
      cases rs with
      | nil => simpa [residualPost, he] using driveTap_nonneg lo hi η s.control r
      | cons t ts => simp [residualPost, he]

/-- Enter the padding phase without altering the registered upper comparator. `u` may be
true on the final tick of a state update, even when the boundary state cells are silent.
The lower comparator and detector output are false; the lower comparator is the threshold
of minus a nonnegative post-cell activation while its symbol input is silent.
Sources: https://doi.org/10.1371/journal.pone.0223451, Figs. 9, 13; Algorithm 1;
https://doi.org/10.1371/journal.pone.0223451.s001, `aut2net.py`. -/
def upperStart {k : ℕ} (m : ℕ) (u : Bool) (s : Boundary k) : QuietFrame m k :=
  let f := quietStart m s
  { f with probe := { f.probe with upper := fun _ => u } }

private lemma upper_false {k : ℕ} (m : ℕ) (s : Boundary k) :
    upperStart m false s = quietStart m s := by rfl

private lemma detector_lower_off (u : Bool) (z : List Bool) :
    detectorOutput (u :: false :: z) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  exact Bool.noConfusion ((detectorOutput_spec _ (by simp)).mp h false (by simp))

/-- When every lower comparator is off, changing only the upper comparator vector leaves
the *entire* next probe state unchanged. This holds for arbitrary states, counters and delay
lines, and after injecting any next pulse (silence, a regular bit, or ε). In particular there
is no spurious detector spike, even when the next period starts without an idle tick.
Sources: https://doi.org/10.1371/journal.pone.0223451, Fig. 13 and Algorithm 1;
https://doi.org/10.1371/journal.pone.0223451.s001, `aut2net.py`. -/
theorem probeTick_upper_irrelevant {m k : ℕ} (lo hi η : ℚ) (f : ProbeFrame m k)
    (u : Row m k → Bool) (pulse : Option (Option Bool)) (hl : ∀ r, f.lower r = false) :
    probeTick lo hi η { f with pulse := pulse, upper := u } =
      probeTick lo hi η { f with pulse := pulse } := by
  simp only [probeTick, hl, detector_lower_off]

/-- Inject a sequence of input pulses into a probe frame, one per tick. An outer `none`
is a quiet input; `some none` injects the ε line. The result contains the full state, including
comparators, detectors, and the state and counter synapses.
Sources: https://doi.org/10.1371/journal.pone.0223451, Figs. 8–13 and Eqs. (1)–(3);
https://doi.org/10.1371/journal.pone.0223451.s001, `aut2net.py`. -/
def probeRun {m k : ℕ} (lo hi η : ℚ) :
    List (Option (Option Bool)) → ProbeFrame m k → ProbeFrame m k
  | [], f => f
  | p :: ps, f => probeRun lo hi η ps (probeTick lo hi η {f with pulse := p})

/-- If every lower comparator is false, clearing any upper vector leaves current detector
outputs and state/counter registers unchanged. After the first and every later tick the entire
frames agree for any common sequence of future inputs, including an immediate ε or regular
probe with zero padding. Thus the residual cannot launch another transition.
Sources: https://doi.org/10.1371/journal.pone.0223451, Fig. 13 and Algorithm 1;
https://doi.org/10.1371/journal.pone.0223451.s001, `aut2net.py`. -/
theorem residual_upper_future {m k : ℕ} (lo hi η : ℚ) (f : ProbeFrame m k)
    (u : Row m k → Bool) (hl : ∀ r, f.lower r = false) :
    let old := {f with upper := u}
    let clear := {f with upper := fun _ => false}
    (old.out = clear.out ∧ old.state = clear.state ∧ old.counters = clear.counters) ∧
    ∀ p ps, probeRun lo hi η (p :: ps) old = probeRun lo hi η (p :: ps) clear := by
  refine ⟨⟨rfl, rfl, rfl⟩, ?_⟩
  intro p ps
  exact congrArg (probeRun lo hi η ps) ((probeTick_upper_irrelevant lo hi η f u p hl).trans
    (probeTick_upper_irrelevant lo hi η f (fun _ => false) p hl).symm)

private theorem idle_upper_start {k : ℕ} (m : ℕ) (lo hi η : ℚ) (s : Boundary k) (u : Bool) :
    idleTick lo hi η (upperStart m u s) = idleTick lo hi η (quietStart m s) := by
  have h := probeTick_upper_irrelevant lo hi η (quietStart m s).probe (fun _ => u) none
    (fun _ => rfl)
  exact congrArg (QuietFrame.mk (inputTick 0 0 0 0 s.input)) h

/-- Initialize the comparator bank from its two physical weighted inputs while the symbol
line is silent: `post` to the upper cell and `-post` to the lower cell. The detector output
does not fire from the upper comparator alone.
Sources: https://doi.org/10.1371/journal.pone.0223451, Fig. 13 and Algorithm 1;
https://doi.org/10.1371/journal.pone.0223451.s001, `aut2net.py`. -/
def handoffFrame {k : ℕ} (m : ℕ) (post : ℚ) (s : Boundary k) : QuietFrame m k :=
  let f := upperStart m (threshold post) s
  { f with probe := { f.probe with lower := fun _ => threshold (-post) } }

private lemma handoff_eq {k : ℕ} (m : ℕ) (post : ℚ) (s : Boundary k) (hp : 0 ≤ post) :
    handoffFrame m post s = upperStart m (threshold post) s := by
  have h : threshold (-post) = false := decide_eq_false (by linarith : ¬1 ≤ -post)
  simp only [handoffFrame, h]; rfl

/-- Assume `0 < lo`, `hi < 1`, `0 < η`, `lo + mη ≤ hi`. When the state weight encodes
the source of the firing row, the first projection of its tapped drive is exactly the silent
state pair with the destination weight. Thus retaining the delayed comparator input uses
the same state and plasticity evolution, including any ticks waiting for the counter ports.
Sources: https://doi.org/10.1371/journal.pone.0223451, Eqs. (1)–(2), Fig. 9 and Algorithm 1;
https://doi.org/10.1371/journal.pone.0223451.s001, `aut2net.py`. -/
theorem driveTap_state {m k : ℕ} {lo hi η : ℚ} (h₀ : 0 < lo) (h₁ : hi < 1)
    (hη : 0 < η) (hh : lo + m * η ≤ hi) (r : Row m k) :
    (driveTap lo hi η (lo + r.src.val * η) r).1 = ⟨0, 0, lo + r.dst.val * η⟩ := by
  have bounded (i : Fin (m + 1)) : lo ≤ lo + i.val * η ∧ lo + i.val * η ≤ hi :=
    ⟨le_add_of_nonneg_right (by positivity),
      le_trans (by gcongr; exact Nat.le_of_lt_succ i.isLt) hh⟩
  let target : StateCells := ⟨0, 0, lo + r.dst.val * η⟩
  have hold (n : ℕ) (z : StateCells × ℚ) (hz : z.1 = target) :
      ((tappedTick lo hi η 0 0)^[n] z).1 = target := by
    induction n generalizing z with
    | zero => exact hz
    | succ n ih =>
      rw [Function.iterate_succ_apply]
      apply ih
      change stateTick lo hi η 0 0 z.1 = target
      rw [hz]
      exact state_quiet (bounded _).1 (bounded _).2
  unfold driveTap
  apply hold
  rw [tappedChain_fst, chain_eval h₀ h₁ _ _ _ (bounded _).1 (bounded _).2]
  change (⟨0, 0, stateTrain lo hi η (decide (r.src < r.dst))
    (trainLength m r.src r.dst) (lo + r.src.val * η)⟩ : StateCells) = target
  rw [stateTrain_spec (Nat.le_of_lt_succ r.src.isLt) (Nat.le_of_lt_succ r.dst.isLt) hη hh]

/-- From a physical padding boundary with any residual upper signal `u`, inject any first
pulse (quiet, regular, or ε). The entire subsequent probe frame, including all registered
detector outputs and state/counter cells, equals the normalized probe for every subsequent
input sequence. At time zero their projected input, weights and detector outputs already agree.
Sources: https://doi.org/10.1371/journal.pone.0223451, Fig. 13 and Algorithm 1;
https://doi.org/10.1371/journal.pone.0223451.s001, `aut2net.py`. -/
theorem handoff_future {m k : ℕ} (lo hi η : ℚ) (s : Boundary k) (u : Bool) :
    let physical := upperStart m u s
    let cleared := quietStart m s
    (quietBoundary physical = quietBoundary cleared ∧ physical.probe.out = cleared.probe.out) ∧
      ∀ p ps, probeRun lo hi η (p :: ps) physical.probe =
        probeRun lo hi η (p :: ps) cleared.probe := by
  refine ⟨⟨rfl, rfl⟩, ?_⟩
  exact (residual_upper_future lo hi η (quietStart m s).probe (fun _ => u) (fun _ => rfl)).2

/-- Run an entire fixed period of `18 + max 5 (3m)` ticks. Retain the actual detector label
(`none` at halt, `some none` for ε), clock input storage concurrently during the occupied
slots, carry the last upper-comparator signal into padding, and clock every remaining slot.
An outer `none` is
exhaustion; a success includes the final frame and the exact remaining budget (zero on runs).
A boundary with zero padding can expose a high upper comparator but no detector spike.
For a stopped machine no successor is interpreted; the physical read ports can still advance.
Sources: https://doi.org/10.1371/journal.pone.0223451, Algorithm 1, Figs. 6–13 and Theorem 1;
https://doi.org/10.1371/journal.pone.0223451.s001, `aut2net.py`. -/
def runPeriod {m k : ℕ} (M : Machine m k) (lo hi η : ℚ) (s : Boundary k) :
    Option ((Option (Option Bool) × QuietFrame m k) × ℕ) := do
  let period := 18 + max 5 (3 * m)
  let (out, left) ← timedBlock M lo hi η s period
  let eps := out.any fun p => p.1.isNone
  let x := clockInputDuring eps (period - left) s.input
  let active := { (out.map Prod.snd).getD s with input := x }
  let post := residualPost M lo hi η s (out.map Prod.fst)
  let (f, remaining) ← ticks (idleTick lo hi η) left (handoffFrame m post active) left
  return ((out.map Prod.fst, f), remaining)

/-- The partial transition sampled only after a whole clock period: return the captured
detector label and the projected physical state at the end of padding. A halt carries no
outgoing transition, and an exhausted or nonzero residual budget yields no successor.
Sources: https://doi.org/10.1371/journal.pone.0223451, Theorem 1, Eqs. (5)–(8);
https://doi.org/10.1371/journal.pone.0223451.s001, `aut2net.py`. -/
def periodStep {m k : ℕ} (M : Machine m k) (lo hi η : ℚ) (s : Boundary k) :
    Option (Option Bool × Boundary k) := do
  let ((label, f), 0) ← runPeriod M lo hi η s | none
  let a ← label
  return (a, quietBoundary f)

private lemma pad_snapshot {m k : ℕ} {lo hi η : ℚ} (hη : 0 < η) (hh : lo + m * η ≤ hi)
    (c : Config m k) (b u : Bool) (n : ℕ) :
    ticks (idleTick lo hi η) n (upperStart m u (snapshot lo η c b)) n =
      some (upperStart m (u && decide (n = 0)) (snapshot lo η c (Bool.not^[n] b)), 0) := by
  have h := runs_ticks (idleTick lo hi η) n (upperStart m u (snapshot lo η c b)) 0
  simp only [Nat.add_zero] at h
  rw [h]
  cases n with
  | zero => simp [Function.iterate_zero]
  | succ n =>
    rw [Function.iterate_succ_apply, idle_upper_start, idle_once hη hh, idle_many hη hh]
    simp only [Nat.succ_ne_zero, decide_false, Bool.and_false, upper_false,
      Function.iterate_succ_apply]

private lemma unread_step {m k : ℕ} (M : Machine m k) (c d : Config m k) (a : Option Bool)
    (h : machineStep M c = some (a, d)) :
    d.unread = (if a.isNone then c.unread else c.unread.tail) := by
  unfold machineStep at h
  split at h
  · cases h; rfl
  · split at h
    · contradiction
    · rename_i bit tail hw
      cases hr : lookup M c (some bit) with
      | none => simp [hr] at h
      | some r => simp only [hr, Option.map_some, Option.some.injEq] at h; cases h; simp [move, hw]

private lemma period_on_snapshot {m k : ℕ} (M : Machine m k) {lo hi η : ℚ}
    (h₀ : 0 < lo) (h₁ : hi < 1) (hη : 0 < η) (hh : lo + m * η ≤ hi)
    (c : Config m k) (b : Bool) :
    let s := snapshot lo η c b
    let used := (circuitBlock M lo hi η s).2
    let period := 18 + max 5 (3*m)
    let left := period - used
    match machineStep M c with
    | some (a,d) => runPeriod M lo hi η s = some ((some a, upperStart m
        (threshold (residualPost M lo hi η s (some a)) && decide (left = 0)) (snapshot lo η d
        (if a.isNone then Bool.not^[period] b else Bool.not^[left] (Bool.not^[used-11] true)))), 0)
    | none => ∃ f, runPeriod M lo hi η s = some ((none, f), 0) ∧ ∀ r, f.probe.out r = false := by
  let s := snapshot lo η c b
  let used := (circuitBlock M lo hi η s).2
  let period := 18 + max 5 (3*m)
  let left := period - used
  have cap : used ≤ period := circuitBlock_bound _ _ _ _ _
  have hx : s.input = readyInput (stackWeight c.unread) b := rfl
  have act := budget_snapshot M h₀ h₁ hη hh c b
  change timedBlock M lo hi η s period = some ((circuitBlock M lo hi η s).1, left) at act
  rw [circuit_eq M h₀ h₁ hη hh, block_snapshot M hη hh] at act
  dsimp only
  cases ht : machineStep M c with
  | none =>
    have hcopy := copy_read c.unread b used
    let q := Bool.not^[used-11] true
    let d : Config m k := {c with unread := c.unread.tail}
    have ha : {s with input := clockInputDuring false used s.input} = snapshot lo η d q := by
      rw [hx, hcopy]; rfl
    have rp : runPeriod M lo hi η s = some ((none, quietStart m (snapshot lo η d
        (Bool.not^[left] q))), 0) := by
      unfold runPeriod
      change (timedBlock M lo hi η s period).bind _ = _
      rw [ht] at act
      rw [act]
      have el : period - left = used := by dsimp [left]; omega
      change ((ticks (idleTick lo hi η) left (handoffFrame m 0
        {s with input := clockInputDuring false (period-left) s.input}) left).bind _) = _
      rw [el, ha, handoff_eq m 0 _ le_rfl, pad_snapshot hη hh]
      simp only [threshold, show ¬ (1 : ℚ) ≤ 0 by norm_num, decide_false, Bool.false_and,
        upper_false]; rfl
    exact ⟨_, rp, fun _ => rfl⟩
  | some p =>
    obtain ⟨a,d⟩ := p
    have hud := unread_step M c d a ht
    rw [ht] at act
    cases a with
    | none =>
      have hu : d.unread = c.unread := hud
      have he : {snapshot lo η d (!b) with input := clockInputDuring true used s.input} =
          snapshot lo η d (Bool.not^[used] b) := by rw [hx, copy_eps, ← hu]; rfl
      unfold runPeriod
      change (timedBlock M lo hi η s period).bind _ = _
      rw [act]
      change (ticks (idleTick lo hi η) left (handoffFrame m
        (residualPost M lo hi η s (some none))
        {snapshot lo η d (!b) with input := clockInputDuring true (period-left) s.input})
        left).bind _ = _
      rw [show period-left = used by dsimp [left]; omega, he,
        handoff_eq _ _ _ (residualPost_nonneg M lo hi η s _), pad_snapshot hη hh]
      have it : Bool.not^[left] (Bool.not^[used] b) = Bool.not^[period] b := by
        rw [← Function.iterate_add_apply, show left + used = period by dsimp [left]; omega]
      simp only [Option.bind_some, it]; rfl
    | some bit =>
      have hu : d.unread = c.unread.tail := hud
      have he : {snapshot lo η d true with input := clockInputDuring false used s.input} =
          snapshot lo η d (Bool.not^[used-11] true) := by rw [hx, copy_read, ← hu]; rfl
      unfold runPeriod
      change (timedBlock M lo hi η s period).bind _ = _
      rw [act]
      change (ticks (idleTick lo hi η) left (handoffFrame m
        (residualPost M lo hi η s (some (some bit)))
        {snapshot lo η d true with input := clockInputDuring false (period-left) s.input})
        left).bind _ = _
      rw [show period-left = used by dsimp [left]; omega, he,
        handoff_eq _ _ _ (residualPost_nonneg M lo hi η s _), pad_snapshot hη hh]
      rfl

private lemma period_step_encode {m k : ℕ} (M : Machine m k) {lo hi η : ℚ}
    (h₀ : 0 < lo) (h₁ : hi < 1) (hη : 0 < η) (hh : lo + m * η ≤ hi)
    (c : Config m k) (b : Bool) : ∃ b', periodStep M lo hi η (snapshot lo η c b) =
      (machineStep M c).map (fun p => (p.1, snapshot lo η p.2 b')) := by
  have hp := period_on_snapshot M h₀ h₁ hη hh c b
  dsimp only at hp
  cases h : machineStep M c with
  | none =>
    rw [h] at hp
    obtain ⟨f,hf,_⟩ := hp
    exact ⟨b, by simp [periodStep,hf]⟩
  | some p =>
    obtain ⟨a,d⟩ := p
    rw [h] at hp
    exact ⟨_, by rw [periodStep, hp]; rfl⟩

private theorem period_samples {m k : ℕ} (M : Machine m k) {lo hi η : ℚ}
    (h₀ : 0 < lo) (h₁ : hi < 1) (hη : 0 < η) (hh : lo + m * η ≤ hi)
    (w : List Bool) (n : ℕ) : ∃ b,
    sample (periodStep M lo hi η) (initialNetwork k lo w) n =
      (sample (machineStep M) (initial m k w) n).map (fun c => snapshot lo η c b) := by
  induction n with
  | zero => exact ⟨true, congrArg some (initial_snapshot m k lo η w)⟩
  | succ n ih =>
    obtain ⟨b,h⟩ := ih
    simp only [sample, h]
    cases hc : sample (machineStep M) (initial m k w) n with
    | none => exact ⟨b, rfl⟩
    | some c =>
      simp only [Option.map_some, Option.bind_some]
      obtain ⟨b', hb⟩ := period_step_encode M h₀ h₁ hη hh c b
      rw [hb]
      cases machineStep M c <;> exact ⟨b', rfl⟩

/-- For `0 < lo`, `hi < 1`, `0 < η`, `lo + mη ≤ hi`, every reached machine configuration
after `n` transitions has a matching physical sample after `n` entire periods. The only
unspecified coordinate is the phase of the alternating copy pair: `c14`, every synapse, and
all other stored cells are fixed by `snapshot`. Executing the next period (including all quiet
ticks) yields exactly the next machine label, or no label at a halt, a silent detector bank,
and zero residual clock budget. This includes every finite prefix of an infinite ε run.
Sources: https://doi.org/10.1371/journal.pone.0223451, Theorem 1, Eqs. (5)–(8);
https://doi.org/10.1371/journal.pone.0223451.s001, `aut2net.py`. -/
theorem fullPeriod_trace {m k : ℕ} (M : Machine m k) {lo hi η : ℚ}
    (h₀ : 0 < lo) (h₁ : hi < 1) (hη : 0 < η) (hh : lo + m * η ≤ hi) (w : List Bool) (n : ℕ) :
    (∃ b, sample (periodStep M lo hi η) (initialNetwork k lo w) n =
      (sample (machineStep M) (initial m k w) n).map (fun c => snapshot lo η c b)) ∧
    ∀ c, sample (machineStep M) (initial m k w) n = some c → ∃ s f,
      sample (periodStep M lo hi η) (initialNetwork k lo w) n = some s ∧
      observe s = encode lo η c ∧
      runPeriod M lo hi η s = some (((machineStep M c).map Prod.fst, f), 0) ∧
      ∀ r, f.probe.out r = false := by
  obtain ⟨b,h⟩ := period_samples M h₀ h₁ hη hh w n
  refine ⟨⟨b,h⟩, ?_⟩
  intro c hc
  have hp := period_on_snapshot M h₀ h₁ hη hh c b
  dsimp only at hp
  rw [hc] at h
  cases ht : machineStep M c with
  | none =>
    rw [ht] at hp
    obtain ⟨f,he,ho⟩ := hp
    exact ⟨_, f, h, rfl, he, ho⟩
  | some p =>
    obtain ⟨a,d⟩ := p
    rw [ht] at hp
    exact ⟨_, _, h, rfl, hp, fun _ => rfl⟩

private theorem epsilon_slack {m k : ℕ} (M : Machine m k) (lo hi η : ℚ) (s t : Boundary k)
    (h : circuitStep M lo hi η s = some (none, t)) :
    (circuitBlock M lo hi η s).2 < 18 + max 5 (3 * m) := by
  unfold circuitStep circuitBlock at h
  unfold circuitBlock
  split at h
  · rename_i r _
    change 8 + max 5 (3 * trainLength m r.src r.dst) < 18 + max 5 (3 * m)
    have := train_bound m r.src r.dst
    omega
  · split at h
    · contradiction
    · split at h <;> simp at h

/-- For `0 < lo`, `hi < 1`, `0 < η`, `lo + mη ≤ hi`, an executed ε-transition from an
encoded configuration preserves the unread stack and flips the copy pair once per physical
tick of the full period. The output is a captured ε, the detector bank is quiet at the end,
and the clock budget is exhausted. In an ε self-loop only the copy phase can change.
Sources: https://doi.org/10.1371/journal.pone.0223451, Theorem 1, Figs. 6, 8 and 13;
https://doi.org/10.1371/journal.pone.0223451.s001, `aut2net.py`. -/
theorem fullPeriod_epsilon {m k : ℕ} (M : Machine m k) {lo hi η : ℚ}
    (h₀ : 0 < lo) (h₁ : hi < 1) (hη : 0 < η) (hh : lo + m * η ≤ hi) (c d : Config m k)
    (b : Bool) (he : machineStep M c = some (none, d)) :
    runPeriod M lo hi η (snapshot lo η c b) = some ((some none,
      quietStart m (snapshot lo η d (Bool.not^[18 + max 5 (3 * m)] b))), 0) := by
  have h := period_on_snapshot M h₀ h₁ hη hh c b
  dsimp only at h
  rw [he] at h
  have step : circuitStep M lo hi η (snapshot lo η c b) = some (none, snapshot lo η d (!b)) := by
    rw [circuitStep, circuit_eq M h₀ h₁ hη hh, block_snapshot M hη hh, he]; rfl
  have hs := epsilon_slack M lo hi η _ _ step
  have hn : 18 + max 5 (3*m) - (circuitBlock M lo hi η (snapshot lo η c b)).2 ≠ 0 := by omega
  simpa only [Option.isNone_none, ↓reduceIte, hn, decide_false, Bool.and_false, upper_false] using h

/-- Assume `0 < lo`, `hi < 1`, `0 < η`, and `lo + mη ≤ hi`. At any reached physical sample
after whole periods, executing all `18 + max 5 (3m)` ticks returns the next detector label
(or a halt), a settled frame, and zero remaining ticks. Every instantiated detector is quiet
at the endpoint; the captured label, not an extra padding spike, is reported.
Sources: https://doi.org/10.1371/journal.pone.0223451, Algorithm 1 and Theorem 1;
https://doi.org/10.1371/journal.pone.0223451.s001, `aut2net.py`. -/
theorem timedBlock_fixed_period {m k : ℕ} (M : Machine m k) {lo hi η : ℚ}
    (h₀ : 0 < lo) (h₁ : hi < 1) (hη : 0 < η) (hh : lo + m * η ≤ hi)
    (w : List Bool) (i : ℕ) (s : Boundary k)
    (hs : sample (periodStep M lo hi η) (initialNetwork k lo w) i = some s) :
    ∃ f, runPeriod M lo hi η s = some (((periodStep M lo hi η s).map Prod.fst, f), 0) ∧
      ∀ r, f.probe.out r = false := by
  obtain ⟨⟨b,h⟩, ht⟩ := fullPeriod_trace M h₀ h₁ hη hh w i
  rw [hs] at h
  cases hc : sample (machineStep M) (initial m k w) i with
  | none => simp [hc] at h
  | some c =>
    obtain ⟨s',f,hs',_,hr,ho⟩ := ht c hc
    rw [hs, Option.some.injEq] at hs'
    subst s'
    refine ⟨f, ?_, ho⟩
    cases hm : machineStep M c with
    | none => rw [hm] at hr; simp [periodStep, hr]
    | some v => rw [hm] at hr; simp [periodStep, hr]

/-- For a deterministic binary machine, `0 < lo`, `hi < 1`, `0 < η`, `lo + mη ≤ hi`,
acceptance after whole, padded periods is equivalent to acceptance by this machine. The
terminal sample must have no successor, empty unread input and final control state. This is
not a formalization of the Turing-machine language-class equivalence in Corollary 1.
Sources: https://doi.org/10.1371/journal.pone.0223451, Theorem 1; acceptance before Corollary 1;
https://doi.org/10.1371/journal.pone.0223451.s001, `aut2net.py`. -/
theorem fullPeriod_accepts_iff {m k : ℕ} (M : Machine m k) {lo hi η : ℚ}
    (h₀ : 0 < lo) (h₁ : hi < 1) (hη : 0 < η) (hh : lo + m * η ≤ hi) (w : List Bool) :
    (∃ i s, sample (periodStep M lo hi η) (initialNetwork k lo w) i = some s ∧
      periodStep M lo hi η s = none ∧ s.input.c14 = 0 ∧
      ∃ q, M.final q = true ∧ s.control = lo + q.val * η) ↔
      ∃ i c, sample (machineStep M) (initial m k w) i = some c ∧ acceptingHalt M c := by
  have accept (c : Config m k) (b : Bool) :
      (periodStep M lo hi η (snapshot lo η c b) = none ∧ stackWeight c.unread = 0 ∧
        ∃ q, M.final q = true ∧ lo + c.state.val * η = lo + q.val * η) ↔ acceptingHalt M c := by
    obtain ⟨b', hb⟩ := period_step_encode M h₀ h₁ hη hh c b
    rw [← block_accept_snapshot M hη hh c b, hb, block_snapshot M hη hh]
    cases machineStep M c <;> simp
  constructor
  · rintro ⟨i,s,hs,ha⟩
    obtain ⟨b,h⟩ := period_samples M h₀ h₁ hη hh w i
    rw [hs] at h
    cases hc : sample (machineStep M) (initial m k w) i with
    | none => simp [hc] at h
    | some c =>
      simp only [hc, Option.map_some, Option.some.injEq] at h
      subst s
      exact ⟨i,c,hc,(accept c b).mp ha⟩
  · rintro ⟨i,c,hc,ha⟩
    obtain ⟨b,h⟩ := period_samples M h₀ h₁ hη hh w i
    exact ⟨i,snapshot lo η c b, by simpa only [hc, Option.map_some] using h, (accept c b).mpr ha⟩

/-- Assume `0 < lo`, `hi < 1`, `0 < η`, `lo + mη ≤ hi`. For unread input `bit :: w`
with no ε row and a matching regular row `r`, if its state/counter drive fills the longest
slot of the period, there is no padding. The returned upper comparator is exactly the
threshold of the tapped pre-final post-cell signal (not automatically false); the other
coordinates encode the regular successor and its copy phase, with zero remaining ticks.
Sources: https://doi.org/10.1371/journal.pone.0223451, Algorithm 1, Figs. 9, 11, 13 and Theorem 1;
https://doi.org/10.1371/journal.pone.0223451.s001, `aut2net.py`. -/
theorem fullPeriod_regular_noPadding {m k : ℕ} (M : Machine m k) {lo hi η : ℚ}
    (h₀ : 0 < lo) (h₁ : hi < 1) (hη : 0 < η) (hh : lo + m * η ≤ hi)
    (c : Config m k) (phase bit : Bool) (w : List Bool) (r : Row m k)
    (hw : c.unread = bit :: w) (he : lookup M c none = none)
    (hr : lookup M c (some bit) = some r)
    (hlen : max 5 (3 * trainLength m r.src r.dst) = max 5 (3 * m)) :
    let s := snapshot lo η c phase
    let period := 18 + max 5 (3 * m)
    runPeriod M lo hi η s = some ((some (some bit), upperStart m
      (threshold (driveTap lo hi η s.control r).2)
      (snapshot lo η (move c r w) (Bool.not^[period - 11] true))), 0) := by
  let s := snapshot lo η c phase
  have query (a : Option Bool) : clockedProbe M lo hi η s a = (lookup M c a).toList :=
    (clockedProbe_eq M hη hh c phase a).trans
      ((circuitProbe_spec M h₀ h₁ hη hh c phase a).trans (probe_snapshot M lo η hη c phase a))
  have hs : s.input = readyInput (stackWeight c.unread) phase := rfl
  have cost : (circuitBlock M lo hi η s).2 = 18 + max 5 (3 * m) := by
    simp [circuitBlock, query, he, hr, hs, ports_ready, hw, hlen]
  have ht : machineStep M c = some (some bit, move c r w) := by
    simp [machineStep, he, hw, hr]
  have h := period_on_snapshot M h₀ h₁ hη hh c phase
  dsimp only at h
  rw [ht] at h
  change runPeriod M lo hi η s = some ((some (some bit),
    upperStart m (_ && decide (_ = 0)) (snapshot lo η (move c r w) _)), 0) at h
  change runPeriod M lo hi η s = _
  dsimp only [s] at cost query h ⊢
  simpa only [cost, Nat.sub_self, decide_true, Bool.and_true, Option.isNone_some,
    Bool.false_eq_true, ↓reduceIte, Function.iterate_zero, id_eq, residualPost, query, hr,
    Option.toList_some] using h

end STDPCounterMachine
