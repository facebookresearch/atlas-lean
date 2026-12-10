/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.ETC.Tuning
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Import-client tests for `CSLibExt.MachineLearning.ETC.Tuning`. -/

namespace CSLibExtTest.ETCTuning

open Cslib.MachineLearning.ETC Real

/-- Horizon `0`: `log 0 = 0`, so the budget is `1`. -/
example (Δ : ℝ) : tunedBudget 0 Δ = 1 := by
  norm_num [tunedBudget]

/-- Gap `0`: `4 / 0 = 0`, so the budget is `1`. -/
example (n : ℕ) : tunedBudget n 0 = 1 := by
  norm_num [tunedBudget]

/-- `n Δ² / 4 = 1`: the logarithm vanishes and the budget is `1`. -/
example : tunedBudget 4 1 = 1 := by
  norm_num [tunedBudget]

/-- `n Δ² / 4 < 1`: the logarithm is negative and the budget is `1`. -/
example : tunedBudget 1 1 = 1 := by
  have h : 4 / (1 : ℝ) ^ 2 * log ((1 : ℕ) * 1 ^ 2 / 4) ≤ 0 := by
    have : log ((1 : ℕ) * (1 : ℝ) ^ 2 / 4) < 0 := log_neg (by norm_num) (by norm_num)
    linarith
  rw [tunedBudget, Nat.ceil_eq_zero.2 h]
  rfl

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

/-- The budget is at least `1` for every horizon and gap. -/
example (n : ℕ) (Δ : ℝ) : 1 ≤ tunedBudget n Δ := one_le_tunedBudget n Δ

/-- The commitment term at horizon `0`. -/
example (Δ : ℝ) (hΔ : 0 < Δ) :
    ((0 : ℕ) : ℝ) * Δ * exp (-(tunedBudget 0 Δ : ℝ) * Δ ^ 2 / 4) ≤ 4 / Δ :=
  mul_exp_neg_tunedBudget_le hΔ 0

/-- The exploration term for `n = 8` and `Δ = 2`: `3 · 2 ≤ 2 + 2 max 0 (log 8)`. -/
example : (3 : ℝ) * 2 ≤ 2 + 4 / 2 * max 0 (log (8 * 2 ^ 2 / 4)) := by
  have h := tunedBudget_mul_le (by norm_num : (0 : ℝ) < 2) 8
  rw [tunedBudget_eight_two] at h
  exact_mod_cast h

/-- The tuned bound for `n = 8` and `Δ = 2`. -/
example :
    (3 : ℝ) * 2 + 8 * 2 * exp (-3 * 2 ^ 2 / 4) ≤
      2 + 4 / 2 * (1 + max 0 (log (8 * 2 ^ 2 / 4))) := by
  have h := tunedBudget_mul_add_mul_exp_le (by norm_num : (0 : ℝ) < 2) 8
  rw [tunedBudget_eight_two] at h
  exact_mod_cast h

end CSLibExtTest.ETCTuning
