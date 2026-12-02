/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.KJacobsthalIntegralCompanionKJacobsthalMulEqIntegral
import MathlibExt.NumberTheory.Recurrences.LucasCompanionIdentity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.RealSqrt

/-!
# Tests for the integral representation of the companion k-Jacobsthal numbers

Concrete instances of `companionKJacobsthal_mul_eq_integral`: the `n = 0` case, where the
reciprocal has a removable singularity, and positive-`n` cases with polynomial integrands.
The even and odd index formulas are also checked by computing the sequence and integrals
separately.
-/

namespace MathlibExtTest.NumberTheory.Recurrences.KJacobsthalIntegralCompanionKJacobsthalMulEqIntegral

open MetaMathlibExt

private theorem lucasV_one_one : lucasV (kJacobsthalParams 1) 1 = 1 := by
  rw [lucasV_eq_lucasU_succ_sub _ (by decide : 1 ≤ 1)]
  simp [lucasU_kJacobsthalParams_two, lucasU_zero]

-- With k = ℓ = 1 and n = 0, the reciprocal has a removable singularity at -1/3.
example : (∫ x in (-1 : ℝ)..1, (2 + 6 * x) * (1 + 3 * x)⁻¹) = 4 := by
  have h := companionKJacobsthal_mul_eq_integral 1 1 0 2 5
  norm_num [companionKJacobsthal_zero, lucasU_one, lucasV_one_one] at h
  linarith

-- For k = 1, ℓ = 2 and n = 1 the endpoints recover 𝒥_{1,2}(3, 7) = 13.
example : (∫ x in (-1 : ℝ)..1, 26 + 18 * x) = 52 := by
  have h := companionKJacobsthal_mul_eq_integral 1 2 1 3 7
  norm_num only [companionKJacobsthal_two, lucasU_kJacobsthalParams_two,
    lucasV_kJacobsthalParams_two, zpow_zero, mul_one] at h
  linarith

-- For k = ℓ = 1 and n = 2 the endpoints recover 𝒥_{1,2}(1, 1) = 3.
example : (∫ x in (-1 : ℝ)..1, (3 + 9 * x) * (1 + 3 * x)) = 24 := by
  have h := companionKJacobsthal_mul_eq_integral 1 1 2 1 1
  norm_num [companionKJacobsthal_two, lucasU_one, lucasV_one_one] at h
  linarith

-- At k = n = 1 the integrands reduce to 1 and 6 + 6x, respectively.
example : (lucasU (kJacobsthalParams 1) 2 : ℝ) = 1 ∧
    (1 / 2 : ℝ) * (∫ x in (-1 : ℝ)..1, (5 + 3 * x) ^ (0 : ℤ)) = 1 := by
  constructor
  · norm_num [lucasU_kJacobsthalParams_two]
  · norm_num [intervalIntegral.integral_const]

example : (lucasU (kJacobsthalParams 1) 3 : ℝ) = 3 ∧
    (1 / 4 : ℝ) * (∫ x in (-1 : ℝ)..1, (6 + 6 * x) * (5 + 3 * x) ^ (0 : ℤ)) = 3 := by
  constructor
  · rw [← companionKJacobsthal_zero_one, companionKJacobsthal_add_two,
      companionKJacobsthal_two, companionKJacobsthal_one]
    norm_num
  · simp only [zpow_zero, mul_one]
    have hc : Continuous (fun _ : ℝ => (6 : ℝ)) := continuous_const
    have hl : Continuous (fun x : ℝ => 6 * x) := continuous_const.mul continuous_id
    rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _) (hl.intervalIntegrable _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
    norm_num

-- The k = 0 odd formula has a constant integrand; its first nontrivial value is 2.
example : (lucasU (kJacobsthalParams 0) 3 : ℝ) = 2 ∧
    (1 / 4 : ℝ) * (∫ _ in (-1 : ℝ)..1, (4 : ℝ)) = 2 := by
  constructor
  · rw [← companionKJacobsthal_zero_one, companionKJacobsthal_add_two,
      companionKJacobsthal_two, companionKJacobsthal_one]
    norm_num
  · norm_num [intervalIntegral.integral_const]

-- For n = 0 the reciprocal cancels even at the endpoints: 5 + 3x is at least 2.
example : (lucasU (kJacobsthalParams 1) 1 : ℝ) = 1 ∧
    (1 / 2 : ℝ) * (∫ x in (-1 : ℝ)..1, (5 + 3 * x) * (5 + 3 * x) ^ (-1 : ℤ)) = 1 := by
  constructor
  · norm_num [lucasU_one]
  · have h : (∫ x in (-1 : ℝ)..1, (5 + 3 * x) * (5 + 3 * x) ^ (-1 : ℤ)) =
        ∫ _ in (-1 : ℝ)..1, (1 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le (by norm_num)] at hx
      have hne : 5 + 3 * x ≠ 0 := by linarith [hx.1]
      simp only [zpow_neg_one, mul_inv_cancel₀ hne]
    rw [h]
    norm_num [intervalIntegral.integral_const]

example : (lucasU (kJacobsthalParams 1) 3 : ℝ) =
    (1 / 4 : ℝ) * ∫ x in (-1 : ℝ)..1, 6 + 6 * x := by
  have h := (lucasU_kJacobsthal_even_odd_eq_integral 1 1).2
  norm_num at h ⊢
  linarith

end MathlibExtTest.NumberTheory.Recurrences.KJacobsthalIntegralCompanionKJacobsthalMulEqIntegral
