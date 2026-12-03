/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Approximation.ChebyshevAnalytic
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.NormNum

open MathlibExt.Analysis.Approximation.ChebyshevInterpolationWanted
open Polynomial

private theorem chebCoeff_linear (k : ℕ) :
    chebCoeff (fun x : ℝ ↦ (x : ℂ)) k = if k = 1 then 1 else 0 := by
  simpa only [Nat.cast_one, Chebyshev.T_one, eval_X] using chebCoeff_T 1 k

-- For the linear function the degree-zero projection at 1 is 0, so the error is 1.
-- The numerical bound for rho = 2, M = 2 and n = 0 is 4.
example : ‖(1 : ℂ) - chebProj (fun x : ℝ ↦ (x : ℂ)) 0 1‖ = 1 ∧
    ‖(1 : ℂ) - chebProj (fun x : ℝ ↦ (x : ℂ)) 0 1‖ ≤
      2 * 2 * ((2 : ℝ) ^ (0 : ℕ))⁻¹ / (2 - 1) := by
  rw [chebProj_zero, chebCoeff_linear]
  norm_num

-- The actual Chebyshev tail of the linear function at 1 has one nonzero term, a₁ T₁(1).
example : (∑' k : ℕ, chebCoeff (fun x : ℝ ↦ (x : ℂ)) (k + 1) *
    (((Chebyshev.T ℝ (k + 1)).eval 1 : ℝ) : ℂ)) = 1 := by
  rw [tsum_eq_single 0]
  · simp [chebCoeff_linear]
  · intro k hk
    simp [chebCoeff_linear, hk]

example : ‖Complex.I - chebProj (fun _ ↦ Complex.I) 2 1‖ ≤ 1 / 2 := by
  have h := norm_sub_chebProj_le_of_analytic (ρ := 2) (M := 1) (f := fun _ ↦ Complex.I)
    (by norm_num) (differentiableOn_const _) (by simp) 2 (x := 1) (by norm_num [Set.mem_Icc])
  norm_num at h ⊢
  exact h
