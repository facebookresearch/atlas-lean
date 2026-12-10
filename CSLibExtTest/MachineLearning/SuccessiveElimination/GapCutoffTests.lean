/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.SuccessiveElimination.GapCutoff
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A gap-dependent sample cutoff for successive elimination: tests

The radius inequality holds at the cutoff itself. For the gap `D = 1`, one arm and `δ = 1` the
cutoff is `⌈128 ln 8⌉ = 267`, where the inequality holds, while it fails at `t = 1`, so the
cutoff is not vacuous. The two upper bounds apply at `D = 1/2`, `k = 4`, `δ = 1/10`. For a large
gap the cutoff is `0`, where the inequality holds by Lean's conventions, as it does with no arms.
-/

namespace CSLibExtTest.MachineLearning.SuccessiveElimination

open Real Cslib.MachineLearning.SuccessiveElimination

/-- The radius inequality at the single round `t = t(D, k, δ)`. -/
example {D δ : ℝ} {k : ℕ} (hD : 0 < D) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    4 * √(log (5 * (k : ℝ) * (gapCutoff D k δ : ℝ) ^ 2 / δ) / (gapCutoff D k δ : ℝ)) ≤ D :=
  four_mul_sqrt_log_div_le_of_gapCutoff_le hD hδ hδ1 le_rfl

/-- For the gap `1`, one arm and `δ = 1`, the cutoff is `⌈128 ln 8⌉ = 267`. -/
theorem gapCutoff_one_one_one : gapCutoff 1 1 1 = 267 := by
  have h8 : log (8 : ℝ) = 3 * log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, log_pow]
    norm_num
  rw [gapCutoff, Nat.ceil_eq_iff (by norm_num)]
  norm_num [h8]
  constructor <;> nlinarith [log_two_gt_d9, log_two_lt_d9]

/-- At `t = 267`, for the gap `1`, one arm and `δ = 1`: `4 √(ln(5 · 267²) / 267) ≤ 1`. -/
example : 4 * √(log (5 * 267 ^ 2) / 267) ≤ (1 : ℝ) := by
  have h := four_mul_sqrt_log_div_le_of_gapCutoff_le (D := 1) (δ := 1) (k := 1) (t := 267)
    one_pos one_pos le_rfl gapCutoff_one_one_one.le
  norm_num at h ⊢
  exact h

/-- At `t = 1`, for the gap `1`, one arm and `δ = 1`, the inequality fails: `4 √(ln 5) > 1`. -/
example : ¬ 4 * √(log (5 * (1 : ℕ) * ((1 : ℕ) : ℝ) ^ 2 / 1) / ((1 : ℕ) : ℝ)) ≤ (1 : ℝ) := by
  have h5 : 1 < log (5 : ℝ) := by
    rw [lt_log_iff_exp_lt (by norm_num)]
    have := exp_one_lt_d9
    norm_num at this ⊢
    linarith
  have hs : 1 < √(log (5 : ℝ)) := by
    rw [lt_sqrt (by norm_num)]
    linarith
  norm_num
  linarith

/-- The two upper bounds at `D = 1/2`, `k = 4`, `δ = 1/10`. -/
example :
    (gapCutoff (1 / 2) 4 (1 / 10) : ℝ) < 128 * log (8 * 4 / (1 / 10 * (1 / 2))) / (1 / 2) ^ 2 + 1 ∧
      (gapCutoff (1 / 2) 4 (1 / 10) : ℝ) ≤ 514 * log (4 / (1 / 10 * (1 / 2))) / (1 / 2) ^ 2 := by
  have h := gapCutoff_lt (D := 1 / 2) (δ := 1 / 10) (k := 4) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h' := gapCutoff_le_of_two_le (D := 1 / 2) (δ := 1 / 10) (k := 4) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  push_cast at h h'
  exact ⟨h, h'⟩

/-- For the gap `100`, one arm and `δ = 1`, the cutoff is `0`, since `ln(8/100) < 0`. -/
example : gapCutoff 100 1 1 = 0 := by
  rw [gapCutoff, Nat.ceil_eq_zero]
  have : log (8 * 1 / (1 * 100) : ℝ) < 0 := log_neg (by norm_num) (by norm_num)
  push_cast
  nlinarith

/-- With no arms the left side is `0`, by the conventions `ln 0 = 0` and `x / 0 = 0`. -/
example (t : ℕ) (δ : ℝ) : 4 * √(log (5 * ((0 : ℕ) : ℝ) * (t : ℝ) ^ 2 / δ) / (t : ℝ)) = 0 := by
  simp

/--
info: 'Cslib.MachineLearning.SuccessiveElimination.gapCutoff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gapCutoff

/--
info: 'Cslib.MachineLearning.SuccessiveElimination.four_mul_sqrt_log_div_le_of_gapCutoff_le' depends
 on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms four_mul_sqrt_log_div_le_of_gapCutoff_le

/--
info: 'Cslib.MachineLearning.SuccessiveElimination.gapCutoff_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gapCutoff_pos

/--
info: 'Cslib.MachineLearning.SuccessiveElimination.gapCutoff_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gapCutoff_lt

/--
info: 'Cslib.MachineLearning.SuccessiveElimination.gapCutoff_le_of_two_le' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gapCutoff_le_of_two_le

end CSLibExtTest.MachineLearning.SuccessiveElimination
