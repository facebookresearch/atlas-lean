/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.ETC.Tuning
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
Import-client tests for `CSLibExt.MachineLearning.ETC.Tuning`.

Each public declaration is tested at `n = 8` and `Δ = 2`, where the budget is `m = 3` and every
inequality is strict, and at `n = 1` and `Δ = 1`, where `m = 1` and the logarithm is negative.
The corner cases `n = 0`, `Δ = 0` and `n Δ² / 4 = 1` are tested in addition.
-/

namespace CSLibExtTest.ETCTuning

open Cslib.MachineLearning.ETC Real

/-! ### The budget -/

/-- A budget above `1`: for `n = 8` and `Δ = 2`, `m = ⌈log 8⌉₊ = 3`, as `2 < log 8 ≤ 3`. -/
theorem tunedBudget_eight_two : tunedBudget 8 2 = 3 := by
  have h2 : (2 : ℝ) < log 8 := by
    rw [lt_log_iff_exp_lt (by norm_num)]
    have h := exp_one_lt_d9
    have h0 := exp_pos 1
    calc exp 2 = exp 1 ^ 2 := by rw [← exp_nat_mul]; norm_num
      _ < 2.7182818286 ^ 2 := by gcongr
      _ < 8 := by norm_num
  have h3 : log 8 ≤ 3 := by
    rw [log_le_iff_le_exp (by norm_num)]
    have h := exp_one_gt_d9.le
    calc (8 : ℝ) ≤ 2.7182818283 ^ 3 := by norm_num
      _ ≤ exp 1 ^ 3 := by gcongr
      _ = exp 3 := by rw [← exp_nat_mul]; norm_num
  have hx : 4 / (2 : ℝ) ^ 2 * log ((8 : ℕ) * 2 ^ 2 / 4) = log 8 := by norm_num
  have hc : ⌈log (8 : ℝ)⌉₊ = 3 := by
    rw [Nat.ceil_eq_iff (by norm_num : (3 : ℕ) ≠ 0)]
    exact ⟨by norm_num [h2], by norm_num [h3]⟩
  rw [tunedBudget, hx, hc]
  rfl

/-- `n Δ² / 4 < 1`: for `n = 1` and `Δ = 1` the logarithm is negative and the budget is `1`. -/
theorem tunedBudget_one_one : tunedBudget 1 1 = 1 := by
  have h : 4 / (1 : ℝ) ^ 2 * log ((1 : ℕ) * 1 ^ 2 / 4) ≤ 0 := by
    have : log ((1 : ℕ) * (1 : ℝ) ^ 2 / 4) < 0 := log_neg (by norm_num) (by norm_num)
    linarith
  rw [tunedBudget, Nat.ceil_eq_zero.2 h]
  rfl

/-- Corner case, horizon `0`: `log 0 = 0`, so the budget is `1`. -/
example (Δ : ℝ) : tunedBudget 0 Δ = 1 := by
  norm_num [tunedBudget]

/-- Corner case, gap `0`: `4 / 0 = 0`, so the budget is `1`. -/
example (n : ℕ) : tunedBudget n 0 = 1 := by
  norm_num [tunedBudget]

/-- Corner case, `n Δ² / 4 = 1`: the logarithm vanishes and the budget is `1`. -/
example : tunedBudget 4 1 = 1 := by
  norm_num [tunedBudget]

/-! ### `one_le_tunedBudget` -/

/-- `one_le_tunedBudget` at `n = 8`, `Δ = 2`, where the budget is `3`. -/
example : 1 ≤ tunedBudget 8 2 ∧ tunedBudget 8 2 = 3 :=
  ⟨one_le_tunedBudget 8 2, tunedBudget_eight_two⟩

/-- `one_le_tunedBudget` at `n = 1`, `Δ = 1`, where the bound `1 ≤ m` is attained. -/
example : 1 ≤ tunedBudget 1 1 ∧ tunedBudget 1 1 = 1 :=
  ⟨one_le_tunedBudget 1 1, tunedBudget_one_one⟩

/-! ### `tunedBudget_mul_le` -/

/-- `tunedBudget_mul_le` at `n = 8`, `Δ = 2`: `3 · 2 ≤ 2 + 2 max 0 (log 8)`. -/
example : (3 : ℝ) * 2 ≤ 2 + 4 / 2 * max 0 (log (8 * 2 ^ 2 / 4)) := by
  have h := tunedBudget_mul_le (by norm_num : (0 : ℝ) < 2) 8
  rw [tunedBudget_eight_two] at h
  exact_mod_cast h

/-- `tunedBudget_mul_le` at `n = 1`, `Δ = 1`, where `log (1 / 4) < 0` and the bound
`1 · 1 ≤ 1 + 4 max 0 (log (1 / 4)) = 1` holds with equality. -/
example : (1 : ℝ) * 1 ≤ 1 + 4 / 1 * max 0 (log (1 * 1 ^ 2 / 4)) ∧
    max 0 (log ((1 : ℝ) * 1 ^ 2 / 4)) = 0 := by
  refine ⟨?_, max_eq_left (log_neg (by norm_num) (by norm_num)).le⟩
  have h := tunedBudget_mul_le (by norm_num : (0 : ℝ) < 1) 1
  rw [tunedBudget_one_one] at h
  exact_mod_cast h

/-! ### `mul_exp_neg_tunedBudget_le` -/

/-- `mul_exp_neg_tunedBudget_le` at `n = 8`, `Δ = 2`: `8 · 2 · exp (-3 · 2² / 4) ≤ 4 / 2`. -/
example : (8 : ℝ) * 2 * exp (-3 * 2 ^ 2 / 4) ≤ 4 / 2 := by
  have h := mul_exp_neg_tunedBudget_le (by norm_num : (0 : ℝ) < 2) 8
  rw [tunedBudget_eight_two] at h
  exact_mod_cast h

/-- `mul_exp_neg_tunedBudget_le` at `n = 1`, `Δ = 1`: `1 · 1 · exp (-1 · 1² / 4) ≤ 4 / 1`. -/
example : (1 : ℝ) * 1 * exp (-1 * 1 ^ 2 / 4) ≤ 4 / 1 := by
  have h := mul_exp_neg_tunedBudget_le (by norm_num : (0 : ℝ) < 1) 1
  rw [tunedBudget_one_one] at h
  exact_mod_cast h

/-! ### `tunedBudget_mul_add_mul_exp_le` -/

/-- `tunedBudget_mul_add_mul_exp_le` at `n = 8`, `Δ = 2`:
`3 · 2 + 8 · 2 · exp (-3 · 2² / 4) ≤ 2 + 2 (1 + max 0 (log 8))`. -/
example :
    (3 : ℝ) * 2 + 8 * 2 * exp (-3 * 2 ^ 2 / 4) ≤
      2 + 4 / 2 * (1 + max 0 (log (8 * 2 ^ 2 / 4))) := by
  have h := tunedBudget_mul_add_mul_exp_le (by norm_num : (0 : ℝ) < 2) 8
  rw [tunedBudget_eight_two] at h
  exact_mod_cast h

/-- `tunedBudget_mul_add_mul_exp_le` at `n = 1`, `Δ = 1`:
`1 · 1 + 1 · 1 · exp (-1 · 1² / 4) ≤ 1 + 4 (1 + max 0 (log (1 / 4)))`. -/
example :
    (1 : ℝ) * 1 + 1 * 1 * exp (-1 * 1 ^ 2 / 4) ≤
      1 + 4 / 1 * (1 + max 0 (log (1 * 1 ^ 2 / 4))) := by
  have h := tunedBudget_mul_add_mul_exp_le (by norm_num : (0 : ℝ) < 1) 1
  rw [tunedBudget_one_one] at h
  exact_mod_cast h

end CSLibExtTest.ETCTuning
