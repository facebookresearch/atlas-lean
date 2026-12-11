/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Nat.Dist
public import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Synaptic arithmetic for counter-machine simulation

Cabessa's network stores a finite control state in an additive plastic synapse and each
unbounded counter in a geometric plastic synapse. The state trigger chain uses the absolute
state distance, as in the supplementary implementation: for the two-state transition from
state 1 to state 0, the signed formula in Algorithm 1, line 30, addresses barred cell 7
in a chain of length 3. The absolute-distance formula addresses barred cell 1.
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
the suffix starting there contains exactly `|j - i|` triples of neurons.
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

private def sigmoid (v : ℚ) := max 0 (min 1 v)

private def topSignal (v : ℚ) := sigmoid (4 * v - 2)

private def popSignal (v : ℚ) := sigmoid (4 * v - 2 * topSignal v - 1)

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
    have h : lo + (i + 1 : ℕ) * η ≤ hi := le_trans (by gcongr <;> omega) hhi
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
    have h : lo + (j + r : ℕ) * η ≤ hi := le_trans (by gcongr <;> omega) hhi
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

end STDPCounterMachine
