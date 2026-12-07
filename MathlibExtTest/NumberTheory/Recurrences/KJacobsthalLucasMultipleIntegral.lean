/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.RealSqrt
import MathlibExt.NumberTheory.Recurrences.KJacobsthalBinet
import MathlibExt.NumberTheory.Recurrences.KJacobsthalIntegralCompanionKJacobsthalMulEqIntegral

open MetaMathlibExt

-- For k = 1, ℓ = 2 and n = 1, the Lucas value is 1² + 4 = 5.
example : (lucasV (kJacobsthalParams 1) (2 * 1) : ℝ) = 5 := by
  norm_num [lucasV_kJacobsthalParams_two]

-- The kernel at these parameters is 5 + 6x. Integrate its two terms independently.
example :
    1 / (2 : ℝ) ^ (1 : ℕ) * ∫ x in (-1 : ℝ)..1,
      ((lucasV (kJacobsthalParams 1) 2 : ℝ) + (1 + 1) * Real.sqrt ((1 : ℝ) ^ 2 + 8) *
          (lucasU (kJacobsthalParams 1) 2 : ℝ) * x) *
        ((lucasV (kJacobsthalParams 1) 2 : ℝ) + Real.sqrt ((1 : ℝ) ^ 2 + 8) *
          (lucasU (kJacobsthalParams 1) 2 : ℝ) * x) ^ ((1 : ℤ) - 1) = 5 := by
  have hV : (lucasV (kJacobsthalParams 1) 2 : ℝ) = 5 := by
    norm_num [lucasV_kJacobsthalParams_two]
  have hU : (lucasU (kJacobsthalParams 1) 2 : ℝ) = 1 := by
    norm_num [lucasU_kJacobsthalParams_two]
  have hΔ : Real.sqrt ((1 : ℝ) ^ 2 + 8) = 3 := by norm_num
  rw [hV, hU, hΔ]
  norm_num only [pow_one, sub_self, zpow_zero, mul_one]
  have hc : IntervalIntegrable (fun _ : ℝ => (5 : ℝ)) MeasureTheory.volume (-1) 1 :=
    continuous_const.intervalIntegrable _ _
  have hx : IntervalIntegrable (fun x : ℝ => 6 * x) MeasureTheory.volume (-1) 1 :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hc hx, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_id]
  norm_num [smul_eq_mul]

-- For k = 1, ℓ = 2 and n = 2, Binet's identities give (2⁴ + (-1)⁴) = 17.
example : (lucasV (kJacobsthalParams 1) (2 * 2) : ℝ) = 17 := by
  obtain ⟨hplus, hminus, _⟩ := kJacobsthal_binet_identities 1 4
  norm_num at hplus hminus
  linarith

-- The nonconstant power contributes a quadratic term: 25 + 60x + 27x².
example :
    1 / (2 : ℝ) ^ (2 : ℕ) * ∫ x in (-1 : ℝ)..1,
      ((lucasV (kJacobsthalParams 1) 2 : ℝ) + (2 + 1) * Real.sqrt ((1 : ℝ) ^ 2 + 8) *
          (lucasU (kJacobsthalParams 1) 2 : ℝ) * x) *
        ((lucasV (kJacobsthalParams 1) 2 : ℝ) + Real.sqrt ((1 : ℝ) ^ 2 + 8) *
          (lucasU (kJacobsthalParams 1) 2 : ℝ) * x) ^ ((2 : ℤ) - 1) = 17 := by
  have hV : (lucasV (kJacobsthalParams 1) 2 : ℝ) = 5 := by
    norm_num [lucasV_kJacobsthalParams_two]
  have hU : (lucasU (kJacobsthalParams 1) 2 : ℝ) = 1 := by
    norm_num [lucasU_kJacobsthalParams_two]
  have hΔ : Real.sqrt ((1 : ℝ) ^ 2 + 8) = 3 := by norm_num
  rw [hV, hU, hΔ]
  calc
    _ = 1 / (2 : ℝ) ^ (2 : ℕ) * ∫ x in (-1 : ℝ)..1, (25 + 60 * x) + 27 * x ^ 2 := by
      congr 1
      apply intervalIntegral.integral_congr
      intro x _
      norm_num [zpow_one]
      ring
    _ = 17 := by
      have hlin : IntervalIntegrable (fun x : ℝ => 25 + 60 * x) MeasureTheory.volume (-1) 1 :=
        Continuous.intervalIntegrable (by fun_prop) _ _
      have hquad : IntervalIntegrable (fun x : ℝ => 27 * x ^ 2) MeasureTheory.volume (-1) 1 :=
        Continuous.intervalIntegrable (by fun_prop) _ _
      have hc : IntervalIntegrable (fun _ : ℝ => (25 : ℝ)) MeasureTheory.volume (-1) 1 :=
        continuous_const.intervalIntegrable _ _
      have hx : IntervalIntegrable (fun x : ℝ => 60 * x) MeasureTheory.volume (-1) 1 :=
        (continuous_const.mul continuous_id).intervalIntegrable _ _
      rw [intervalIntegral.integral_add hlin hquad, intervalIntegral.integral_add hc hx,
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id,
        intervalIntegral.integral_const_mul, integral_pow]
      norm_num [smul_eq_mul]

-- Client: the formula also applies to the boundary parameter k = 0.
example : (lucasV (kJacobsthalParams 0) 2 : ℝ) =
    1 / (2 : ℝ) * ∫ _ in (-1 : ℝ)..1, (4 : ℝ) := by
  simpa [lucasU_kJacobsthalParams_two, lucasV_kJacobsthalParams_two] using
    lucasV_kJacobsthal_mul_eq_integral 0 2 1
