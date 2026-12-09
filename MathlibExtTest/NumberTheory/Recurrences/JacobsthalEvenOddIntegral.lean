/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import MathlibExt.NumberTheory.Recurrences.JacobsthalEvenOddIntegral

open MetaMathlibExt

-- At n = 1 the even integrand is constant, and the odd integrand is 6 + 6x.
example : (1 : ℝ) / 2 ^ (1 : ℕ) *
    (∫ x in (-1 : ℝ)..1, (5 + 3 * x) ^ ((1 : ℤ) - 1)) = 1 := by
  norm_num [intervalIntegral.integral_const]

example : (1 : ℝ) / 2 ^ (1 + 1 : ℕ) *
    (∫ x in (-1 : ℝ)..1,
      (1 + 5 + 3 * (1 + 1) * x) * (5 + 3 * x) ^ ((1 : ℤ) - 1)) = 3 := by
  norm_num only [zpow_zero, mul_one]
  have hlinear : IntervalIntegrable (fun x : ℝ => 6 * x) MeasureTheory.volume (-1) 1 :=
    (continuous_const.mul continuous_id).intervalIntegrable ..
  rw [intervalIntegral.integral_add intervalIntegrable_const hlinear,
    intervalIntegral.integral_const_mul, integral_id]
  norm_num [intervalIntegral.integral_const]

-- At n = 0 the odd integrand contains a reciprocal, not a natural-number power.
example : (1 : ℝ) / 2 ^ (0 + 1 : ℕ) *
    (∫ x in (-1 : ℝ)..1,
      (0 + 5 + 3 * (0 + 1) * x) * (5 + 3 * x) ^ ((0 : ℤ) - 1)) = 1 := by
  have h : (∫ x in (-1 : ℝ)..1, (5 + 3 * x) * (5 + 3 * x)⁻¹) = ∫ _ in (-1 : ℝ)..1, (1 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by norm_num)] at hx
    exact mul_inv_cancel₀ (by linarith [hx.1])
  norm_num [h, zpow_neg_one, intervalIntegral.integral_const]

-- The public theorem supplies both identities to a client at n = 1.
example :
    (lucasU (kJacobsthalParams 1) 2 : ℝ) =
        1 / 2 ^ (1 : ℕ) * ∫ x in (-1 : ℝ)..1, (5 + 3 * x) ^ ((1 : ℤ) - 1) ∧
      (lucasU (kJacobsthalParams 1) 3 : ℝ) =
        1 / 2 ^ (1 + 1 : ℕ) * ∫ x in (-1 : ℝ)..1,
          (1 + 5 + 3 * (1 + 1) * x) * (5 + 3 * x) ^ ((1 : ℤ) - 1) := by
  simpa only [Nat.cast_one] using jacobsthal_even_odd_eq_integral 1
