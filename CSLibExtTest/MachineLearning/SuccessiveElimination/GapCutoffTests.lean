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

For the gap `D = 1/2`, `k = 4` arms and `δ = 1/2`, the argument of the logarithm is
`8k / (δ D) = 128 = 2^7`, so the cutoff is `⌈512 · 7 ln 2⌉ = ⌈2484.24…⌉ = 2485`. The cutoff is
positive, the radius inequality holds at it, and it fails at `t = 1000`, less than half the
cutoff, so the cutoff is not vacuous; the bound `t(D, k, δ) < 128 ln(8k/(δD))/D² + 1` then gives
`512 ln 128 > 2484`, and the order bound gives `2485 ≤ 514 ln 16 / (1/2)²`.

For the gap `1`, one arm and `δ = 1` the cutoff is `⌈128 ln 8⌉ = 267`, where the inequality holds,
while it fails at `t = 1`. The two upper bounds also apply at `D = 1/2`, `k = 4`, `δ = 1/10`. For
a large gap the cutoff is `0`, where the inequality holds by Lean's conventions, as it does with no
arms.
-/

namespace CSLibExtTest.MachineLearning.SuccessiveElimination

open Real Cslib.MachineLearning.SuccessiveElimination

/-! ### The gap `1/2`, four arms and `δ = 1/2` -/

/-- For the gap `1/2`, four arms and `δ = 1/2`, the cutoff is `⌈512 · 7 ln 2⌉ = 2485`. -/
theorem gapCutoff_half_four_half : gapCutoff (1 / 2) 4 (1 / 2) = 2485 := by
  have h128 : log (8 * ((4 : ℕ) : ℝ) / (1 / 2 * (1 / 2))) = 7 * log 2 := by
    rw [show 8 * ((4 : ℕ) : ℝ) / (1 / 2 * (1 / 2)) = 2 ^ 7 by norm_num, log_pow]
    norm_num
  rw [gapCutoff, h128, Nat.ceil_eq_iff (by norm_num)]
  norm_num
  constructor <;> nlinarith [log_two_gt_d9, log_two_lt_d9]

/-- The same cutoff is positive. -/
example : 0 < gapCutoff (1 / 2) 4 (1 / 2) :=
  gapCutoff_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The radius inequality at the cutoff `t = 2485`:
`4 √(ln(5 · 4 · 2485² / (1/2)) / 2485) ≤ 1/2`. -/
example : 4 * √(log (5 * ((4 : ℕ) : ℝ) * ((2485 : ℕ) : ℝ) ^ 2 / (1 / 2)) / ((2485 : ℕ) : ℝ)) ≤
    1 / 2 :=
  four_mul_sqrt_log_div_le_of_gapCutoff_le (by norm_num) (by norm_num) (by norm_num)
    gapCutoff_half_four_half.le

/-- At `t = 1000`, less than half the cutoff, the radius inequality fails: `ln(4 · 10⁷) > 16`, so
`4 √(ln(4 · 10⁷) / 1000) > 1/2`. -/
example :
    ¬ 4 * √(log (5 * ((4 : ℕ) : ℝ) * ((1000 : ℕ) : ℝ) ^ 2 / (1 / 2)) / ((1000 : ℕ) : ℝ)) ≤
      1 / 2 := by
  have hL : 16 < log (5 * ((4 : ℕ) : ℝ) * ((1000 : ℕ) : ℝ) ^ 2 / (1 / 2)) := by
    rw [lt_log_iff_exp_lt (by norm_num)]
    have h16 : exp 16 = exp 1 ^ 16 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [h16]
    calc exp 1 ^ 16 < 2.7182818286 ^ 16 :=
          pow_lt_pow_left₀ exp_one_lt_d9 (exp_pos 1).le (by norm_num)
      _ < 5 * ((4 : ℕ) : ℝ) * ((1000 : ℕ) : ℝ) ^ 2 / (1 / 2) := by norm_num
  have hs : 1 / 8 <
      √(log (5 * ((4 : ℕ) : ℝ) * ((1000 : ℕ) : ℝ) ^ 2 / (1 / 2)) / ((1000 : ℕ) : ℝ)) := by
    rw [lt_sqrt (by norm_num), lt_div_iff₀ (by norm_num)]
    push_cast at hL ⊢
    linarith
  intro h
  linarith

/-- With the value `2485`, the bound `t(D, k, δ) < 128 ln(8k/(δD))/D² + 1` gives
`128 ln 128 / (1/2)² > 2484`. -/
example : 2484 < 128 * log (8 * ((4 : ℕ) : ℝ) / (1 / 2 * (1 / 2))) / (1 / 2) ^ 2 := by
  have h := gapCutoff_lt (D := 1 / 2) (δ := 1 / 2) (k := 4) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  rw [gapCutoff_half_four_half] at h
  push_cast at h ⊢
  linarith

/-- With the value `2485`, the order bound reads `2485 ≤ 514 ln 16 / (1/2)²`, about `5700`. -/
example : (2485 : ℝ) ≤ 514 * log (((4 : ℕ) : ℝ) / (1 / 2 * (1 / 2))) / (1 / 2) ^ 2 := by
  have h := gapCutoff_le_of_two_le (D := 1 / 2) (δ := 1 / 2) (k := 4) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [gapCutoff_half_four_half] at h
  exact_mod_cast h

/-! ### Further values -/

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
