/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.EReal.Operations
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sign-constrained three-segment least squares

A cut `u` follows the first `u` observations. On `[0,a)` fit the observed mean only if it
is positive; on `[a,b)` fit zero; on `[b,n)` fit the observed mean only if it is negative.
An empty end costs zero; a nonempty end with the wrong sign costs `⊤`, not the cost of a
zero fit. The observations are the first `n` entries of `x`, indexed starting at zero.

Lemaitre, Tannier, Gautier and Sagot, *Precise detection of rearrangement breakpoints in
mammalian chromosomes* (2008), Methods, “Refining the breakpoints”, Equation (1) and Lemma 1,
<https://doi.org/10.1186/1471-2105-9-286>. Their observations are `1`, `0`, or `-1` after
uncovered positions have been removed. Only the order and arithmetic of real sums enter the
argument, so the results also apply to arbitrary real data. We use `a ≤ b`, the conclusion
of the proof of Lemma 1: the middle segment may be empty but need not be.

`loss_eq_sub_gains` is the expansion of the residuals. `maximizers_ordered` and
`loss_minimal_iff` characterize all optimal pairs. The identity `firstGain_reverse_neg`
expresses a suffix gain as a prefix gain on the reversed, negated observations.
-/

@[expose] public section

namespace MathlibExt.Probability.Statistics.SignConstrainedSegmentation

open Finset

/-- Improvement over a zero fit for an end of length `k` and total `s`, oriented so its
required sign is positive. The empty end has gain zero (`s ^ 2 / 0 = 0` in `ℝ`);
a nonempty inadmissible end has gain `⊥`. -/
noncomputable def endGain (k : ℕ) (s : ℝ) : EReal :=
  if k = 0 ∨ 0 < s then ((s ^ 2 / k : ℝ) : EReal) else ⊥

/-- On admissible ends this is precisely the square of the paper's standardized signed sum.
For the last end use the negative of its sum, turning minimization into maximization. -/
theorem endGain_eq_standardized_sq {k : ℕ} {s : ℝ} (h : k = 0 ∨ 0 < s) :
    endGain k s = (((s / Real.sqrt k) ^ 2 : ℝ) : EReal) := by
  simp [endGain, h, div_pow, Real.sq_sqrt (Nat.cast_nonneg k)]

/-- First-end gain at `u`, from the sum of the first `u` observations. -/
noncomputable def firstGain (x : ℕ → ℝ) (u : ℕ) : EReal :=
  endGain u (∑ i ∈ range u, x i)

/-- Last-end gain at `u` for a sample of size `n`, using the negative of the suffix total. -/
noncomputable def lastGain (x : ℕ → ℝ) (n u : ℕ) : EReal :=
  endGain (n - u) (-(∑ i ∈ Ico u n, x i))

/-- Sum of the three segments' squared residuals (Equation (1)), or `⊤` for infeasible cuts
or an inadmissible nonempty end. The fitted heights on the ends are the actual sample means. -/
noncomputable def loss (x : ℕ → ℝ) (n a b : ℕ) : EReal :=
  if a ≤ b ∧ b ≤ n ∧ (a = 0 ∨ 0 < ∑ i ∈ range a, x i) ∧
      (b = n ∨ (∑ i ∈ Ico b n, x i) < 0) then
    (((∑ i ∈ range a, (x i - (range a).expect x) ^ 2) +
      (∑ i ∈ Ico a b, x i ^ 2) + (∑ i ∈ Ico b n, (x i - (Ico b n).expect x) ^ 2) : ℝ) : EReal)
  else ⊤

/-- Exactly the ordered cuts with the required signs (or empty ends) have finite loss. -/
theorem loss_lt_top_iff (x : ℕ → ℝ) (n a b : ℕ) :
    loss x n a b < ⊤ ↔ a ≤ b ∧ b ≤ n ∧ (a = 0 ∨ 0 < ∑ i ∈ range a, x i) ∧
      (b = n ∨ (∑ i ∈ Ico b n, x i) < 0) := by
  unfold loss
  split
  · rename_i h
    exact iff_of_true (EReal.coe_lt_top _) h
  · rename_i h
    exact iff_of_false (lt_irrefl _) h

private theorem centered_energy (s : Finset ℕ) (x : ℕ → ℝ) :
    ∑ i ∈ s, (x i - s.expect x) ^ 2 =
      (∑ i ∈ s, x i ^ 2) - (∑ i ∈ s, x i) ^ 2 / s.card := by
  by_cases he : s = ∅
  · simp [he]
  have hc : (s.card : ℝ) ≠ 0 := by
    exact_mod_cast Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr he)
  have expand (i : ℕ) : (x i - s.expect x) ^ 2 =
      x i ^ 2 - x i * (2 * s.expect x) + (s.expect x) ^ 2 := by ring
  simp_rw [expand]
  rw [sum_add_distrib, sum_sub_distrib, ← Finset.sum_mul, sum_const, nsmul_eq_mul,
    expect_eq_sum_div_card]
  field_simp
  ring

/-- Expanding Equation (1) separates the two cuts. The equality is in the extended reals:
an inadmissible end contributes a bottom gain and the entire ordered pair has infinite loss. -/
theorem loss_eq_sub_gains (x : ℕ → ℝ) {n a b : ℕ} (hab : a ≤ b) (hbn : b ≤ n) :
    loss x n a b = ((∑ i ∈ range n, x i ^ 2 : ℝ) : EReal) - firstGain x a - lastGain x n b := by
  have he := sum_range_add_sum_Ico (fun i => x i ^ 2) hab
  have hf := sum_range_add_sum_Ico (fun i => x i ^ 2) hbn
  have hz : n - b = 0 ↔ b = n := by omega
  unfold loss firstGain lastGain endGain
  by_cases h₁ : a = 0 ∨ 0 < ∑ i ∈ range a, x i <;>
    by_cases h₃ : b = n ∨ (∑ i ∈ Ico b n, x i) < 0 <;>
    simp only [hab, hbn, h₁, h₃, hz, neg_pos, and_self, and_false, false_and,
      ite_true, ite_false, EReal.top_sub_bot, EReal.coe_sub_bot, EReal.top_sub_coe,
      ← EReal.coe_sub]
  norm_cast
  rw [centered_energy, centered_energy, card_range, Nat.card_Ico, neg_sq]
  linarith

/-- An empty prefix has zero gain (also for an empty sample). -/
@[simp] theorem firstGain_zero (x : ℕ → ℝ) : firstGain x 0 = 0 := by
  simp [firstGain, endGain]

/-- An empty suffix has zero gain. -/
@[simp] theorem lastGain_self (x : ℕ → ℝ) (n : ℕ) : lastGain x n n = 0 := by
  simp [lastGain, endGain]

private theorem endGain_lt_of_shorter {j k : ℕ} {s t : ℝ} (hj : 0 < j) (hjk : j < k)
    (hs : 0 < s) (hst : s ≤ t) : endGain k s < endGain j t := by
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have hjk' : (j : ℝ) < k := by exact_mod_cast hjk
  simp only [endGain, hs, hs.trans_le hst, or_true, ite_true, EReal.coe_lt_coe_iff]
  exact (div_lt_div_of_pos_left (sq_pos_of_pos hs) hj' hjk').trans_le
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ hs.le hst 2) hj'.le)

/-- Any first-gain maximizer is at or before any last-gain maximizer, including all ties.
A crossing would let one of the ends be shortened without decreasing its signed total. -/
theorem maximizers_ordered (x : ℕ → ℝ) {n a b : ℕ} (ha : a ≤ n) (hb : b ≤ n)
    (h₁ : ∀ u ≤ n, firstGain x u ≤ firstGain x a)
    (h₃ : ∀ u ≤ n, lastGain x n u ≤ lastGain x n b) : a ≤ b := by
  by_contra! hba
  have ha0 : a ≠ 0 := by omega
  have hnb : n - b ≠ 0 := by omega
  have hp : 0 < ∑ i ∈ range a, x i := by
    by_contra hn
    have hz := h₁ 0 (Nat.zero_le _)
    simp [firstGain, endGain, ha0, hn] at hz
  have hq : 0 < -(∑ i ∈ Ico b n, x i) := by
    by_contra hn
    have hz := h₃ n le_rfl
    rw [lastGain_self] at hz
    simp [lastGain, endGain, hnb, hn] at hz
  by_cases h : (∑ i ∈ range a, x i) ≤ ∑ i ∈ range b, x i
  · have hb0 : 0 < b := by
      by_contra! hb0
      have := hp.trans_le h
      simp [Nat.eq_zero_of_le_zero hb0] at this
    exact (not_lt_of_ge (h₁ b hb)) (endGain_lt_of_shorter hb0 hba hp h)
  · have h' : -(∑ i ∈ Ico b n, x i) ≤ -(∑ i ∈ Ico a n, x i) := by
      linarith [sum_range_add_sum_Ico x ha, sum_range_add_sum_Ico x hb]
    have hna : 0 < n - a := by
      by_contra! hn
      have := hq.trans_le h'
      simp [show a = n by omega] at this
    exact (not_lt_of_ge (h₃ a ha)) (endGain_lt_of_shorter hna (by omega) hq h')

/-- Every independently maximizing pair minimizes the direct residual loss over ordered cuts. -/
theorem loss_minimal_of_maximizers (x : ℕ → ℝ) {n a b : ℕ} (ha : a ≤ n) (hb : b ≤ n)
    (h₁ : ∀ u ≤ n, firstGain x u ≤ firstGain x a)
    (h₃ : ∀ u ≤ n, lastGain x n u ≤ lastGain x n b)
    {u v : ℕ} (huv : u ≤ v) (hvn : v ≤ n) : loss x n a b ≤ loss x n u v := by
  rw [loss_eq_sub_gains x (maximizers_ordered x ha hb h₁ h₃) hb, loss_eq_sub_gains x huv hvn]
  exact EReal.sub_le_sub (EReal.sub_le_sub le_rfl (h₁ u (huv.trans hvn))) (h₃ v hvn)

/-- The independent maxima exist and give feasible cuts minimizing Equation (1), even for `n = 0`.
No tie-breaking rule is needed. -/
theorem exists_optimal_cuts (x : ℕ → ℝ) (n : ℕ) :
    ∃ a b, a ≤ b ∧ b ≤ n ∧ (∀ u ≤ n, firstGain x u ≤ firstGain x a) ∧
      (∀ v ≤ n, lastGain x n v ≤ lastGain x n b) ∧
      (∀ u v, u ≤ v → v ≤ n → loss x n a b ≤ loss x n u v) := by
  have pick (g : ℕ → EReal) : ∃ a ≤ n, ∀ u ≤ n, g u ≤ g a := by
    obtain ⟨a, ha, h⟩ := (range (n + 1)).exists_max_image g (by simp)
    simp only [mem_range, Nat.lt_succ_iff] at ha h
    exact ⟨a, ha, h⟩
  obtain ⟨a, ha, h₁⟩ := pick (firstGain x)
  obtain ⟨b, hb, h₃⟩ := pick (lastGain x n)
  exact ⟨a, b, maximizers_ordered x ha hb h₁ h₃, hb, h₁, h₃,
    fun _ _ => loss_minimal_of_maximizers x ha hb h₁ h₃⟩

/-- Conversely, every optimal ordered pair consists of two independent maximizers. In
particular the description classifies all solutions, not just a particular scan's choice. -/
theorem loss_minimal_iff (x : ℕ → ℝ) {n a b : ℕ} (hab : a ≤ b) (hb : b ≤ n) :
    (∀ u v, u ≤ v → v ≤ n → loss x n a b ≤ loss x n u v) ↔
      (∀ u ≤ n, firstGain x u ≤ firstGain x a) ∧ (∀ v ≤ n, lastGain x n v ≤ lastGain x n b) := by
  refine ⟨fun hm => ?_, fun ⟨h₁, h₃⟩ _ _ => loss_minimal_of_maximizers x (hab.trans hb) hb h₁ h₃⟩
  obtain ⟨c, d, hcd, hd, hcmax, hdmax, _⟩ := exists_optimal_cuts x n
  have h := hm c d hcd hd
  rw [loss_eq_sub_gains x hab hb, loss_eq_sub_gains x hcd hd] at h
  have aux (e : ℝ) {fc fd fa fb : EReal}
      (h₁ : fa ≤ fc) (h₃ : fb ≤ fd) (hc : fc ≠ ⊤) (hd : fd ≠ ⊤)
      (hc' : fc ≠ ⊥) (hd' : fd ≠ ⊥) (h : (e : EReal) - fa - fb ≤ (e : EReal) - fc - fd) :
      fc = fa ∧ fd = fb := by
    lift fc to ℝ using ⟨hc, hc'⟩
    lift fd to ℝ using ⟨hd, hd'⟩
    cases fa <;> cases fb <;> simp_all [← EReal.coe_sub]
    constructor <;> linarith
  have noTop (k : ℕ) (s : ℝ) : endGain k s ≠ ⊤ := by unfold endGain; split <;> simp
  have c0 := hcmax 0 (Nat.zero_le n)
  have dn := hdmax n le_rfl
  rw [firstGain_zero] at c0
  rw [lastGain_self] at dn
  obtain ⟨hc, hd'⟩ := aux _ (hcmax a (hab.trans hb)) (hdmax b hb) (noTop _ _) (noTop _ _)
    ((EReal.bot_lt_zero.trans_le c0).ne') ((EReal.bot_lt_zero.trans_le dn).ne') h
  exact ⟨fun u hu => (hcmax u hu).trans_eq hc, fun v hv => (hdmax v hv).trans_eq hd'⟩

/-- For `k ≤ n`, the prefix of length `k` of the reversed, negated sample has the same gain
as the suffix starting at cut `n - k`, also of length `k`. This includes empty ends and
inadmissible ends (both gains are `⊥` in the latter case). -/
theorem firstGain_reverse_neg (x : ℕ → ℝ) {n k : ℕ} (hk : k ≤ n) :
    firstGain (fun i => -x (n - 1 - i)) k = lastGain x n (n - k) := by
  have hr : (∑ i ∈ range k, x (n - 1 - i)) = ∑ i ∈ Ico (n - k) n, x i := by
    cases n with
    | zero => simp [show k = 0 by omega]
    | succ m =>
      simpa [Nat.Ico_zero_eq_range] using
        (sum_Ico_reflect x 0 (m := k) (n := m) hk)
  simp [firstGain, lastGain, sum_neg_distrib, hr, Nat.sub_sub_self hk]

end MathlibExt.Probability.Statistics.SignConstrainedSegmentation
