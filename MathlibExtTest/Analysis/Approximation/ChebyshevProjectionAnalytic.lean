/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Approximation.ChebyshevAnalytic
import MathlibExt.Analysis.Approximation.ChebyshevProjectionTail
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open MathlibExt.Analysis.Approximation.ChebyshevInterpolationWanted

-- For the zero function, the degree-zero projection error at the left endpoint vanishes.
-- Compute the tail independently of the analytic projection error bound.
example : chebProj (fun _ ↦ (0 : ℂ)) 0 (-1) = 0 := by
  have hLip : LipschitzOnWith 0 (fun _ : ℝ ↦ (0 : ℂ)) (Set.Icc (-1) 1) :=
    fun _ _ _ _ ↦ by simp
  have htail := hasSum_chebCoeff_tail_of_lipschitz hLip 0 (x := -1) (by norm_num [Set.mem_Icc])
  have hc := norm_chebCoeff_le_of_analytic (ρ := 2) (M := 0) (f := fun _ ↦ (0 : ℂ))
    (by norm_num) (differentiableOn_const _) (by simp)
  have hzero (k : ℕ) : chebCoeff (fun _ ↦ (0 : ℂ)) (k + (0 + 1)) = 0 :=
    norm_le_zero_iff.mp (by simpa using hc.2 (k + (0 + 1)) (by omega))
  simp only [hzero, zero_mul, zero_sub] at htail
  simpa using htail.unique (hasSum_zero : HasSum (fun _ : ℕ ↦ (0 : ℂ)) 0)

-- For rho = 2 and n = 2, the majorant starts at 2 / 2^3 and sums to 1/2.
example : HasSum (fun k : ℕ ↦ 2 * ((2 : ℝ) ^ (k + 3))⁻¹) (1 / 2) := by
  have h := (hasSum_geometric_of_abs_lt_one (r := (2 : ℝ)⁻¹) (by norm_num)).mul_left
    (1 / 4 : ℝ)
  convert h using 1
  · funext k
    rw [pow_add, mul_inv, inv_pow]
    norm_num
    ring
  · norm_num

example : ‖Complex.I - chebProj (fun _ ↦ Complex.I) 2 1‖ ≤ 1 / 2 := by
  have h := norm_sub_chebProj_le_of_analytic (ρ := 2) (M := 1) (f := fun _ ↦ Complex.I)
    (by norm_num) (differentiableOn_const _) (by simp) 2 (x := 1) (by norm_num [Set.mem_Icc])
  norm_num at h ⊢
  exact h
