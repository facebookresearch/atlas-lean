/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.NormNum.RealSqrt
import MathlibExt.NumberTheory.Recurrences.KJacobsthalBinet
import MathlibExt.NumberTheory.Recurrences.KJacobsthalIntegralCompanionKJacobsthalMulEqIntegral

open MetaMathlibExt

-- At k = 0 and n = 1, the even-indexed term is 4.
example : (lucasV (kJacobsthalParams 0) (2 * 1) : ℝ) = 4 := by
  norm_num [lucasV_kJacobsthalParams_two]

example :
    1 / (2 : ℝ) ^ (1 : ℕ) * ∫ x in (-1 : ℝ)..1,
      ((0 : ℝ) ^ 2 + 4 + 0 * (1 + 1) * Real.sqrt (0 ^ 2 + 8) * x) *
        ((0 : ℝ) ^ 2 + 4 + 0 * Real.sqrt (0 ^ 2 + 8) * x) ^ ((1 : ℤ) - 1) = 4 := by
  norm_num [intervalIntegral.integral_const, smul_eq_mul]

-- At k = 1 and n = 1, the roots 2 and -1 give the odd-indexed term 7.
example : (lucasV (kJacobsthalParams 1) (2 * 1 + 1) : ℝ) = 7 := by
  have hΔ : Real.sqrt ((1 : ℝ) ^ 2 + 8) = 3 := by norm_num
  obtain ⟨hp, hm, _⟩ := kJacobsthal_binet_identities 1 3
  norm_num [hΔ] at hp hm
  linarith

-- The odd kernel is 14 + 6x; its linear term integrates to zero.
example :
    1 / (2 : ℝ) ^ (1 + 1 : ℕ) * ∫ x in (-1 : ℝ)..1,
      (1 * ((1 : ℝ) ^ 2 + 8) + 1 ^ 2 + 4 + 1 * (1 + 1) * Real.sqrt (1 ^ 2 + 8) * x) *
        ((1 : ℝ) ^ 2 + 4 + 1 * Real.sqrt (1 ^ 2 + 8) * x) ^ ((1 : ℤ) - 1) = 7 := by
  have hΔ : Real.sqrt ((1 : ℝ) ^ 2 + 8) = 3 := by norm_num
  have hc : IntervalIntegrable (fun _ : ℝ => (14 : ℝ)) MeasureTheory.volume (-1) 1 :=
    continuous_const.intervalIntegrable _ _
  have hx : IntervalIntegrable (fun x : ℝ => 6 * x) MeasureTheory.volume (-1) 1 :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  calc
    _ = 1 / 4 * ∫ x in (-1 : ℝ)..1, (14 : ℝ) + 6 * x := by norm_num [hΔ]
    _ = _ := by
      rw [intervalIntegral.integral_add hc hx, intervalIntegral.integral_const,
        intervalIntegral.integral_const_mul, integral_id]
      norm_num [smul_eq_mul]

-- Client: the even formula at k = 0, n = 1, reduces to a constant integral.
example : (lucasV (kJacobsthalParams 0) 2 : ℝ) =
    1 / (2 : ℝ) * ∫ _ in (-1 : ℝ)..1, (4 : ℝ) := by
  simpa using (lucasV_kJacobsthal_even_odd_eq_integral 0 1).1
