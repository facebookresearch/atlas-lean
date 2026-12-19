/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.DmitrievDynkin
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Matrix Complex Finset

-- The angle collapses to zero at order two: even reducible chains have real spectrum.
example {P : Matrix (Fin 2) (Fin 2) ℝ} (hp : P ∈ rowStochastic ℝ (Fin 2))
    {z : ℂ} (hz : z ∈ spectrum ℂ (P.map (algebraMap ℝ ℂ))) : z.im = 0 := by
  have bound := abs_im_le_cot_mul_one_sub_re_of_rowStochastic (by decide : 2 ≤ 2) hp hz
  simpa [Real.cot_eq_cos_div_sin] using bound

-- At order four the sector excludes a point strictly inside the unit disk.
example {P : Matrix (Fin 4) (Fin 4) ℝ} (hp : P ∈ rowStochastic ℝ (Fin 4)) :
    (3 / 4 + I / 2 : ℂ) ∉ spectrum ℂ (P.map (algebraMap ℝ ℂ)) := by
  intro hz
  have h := abs_im_le_cot_mul_one_sub_re_of_rowStochastic (by decide : 2 ≤ 4) hp hz
  have cot : Real.cot (Real.pi / 4) = 1 := by
    rw [Real.cot_eq_cos_div_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]
    exact div_self (by positivity)
  norm_num [cot, Complex.div_re, Complex.div_im] at h

-- Equality at the cycle's nonreal boundary eigenvalue i, not just at the trivial root one.
example : Complex.I ∈ spectrum ℂ (((finRotate 4).permMatrix ℝ).map (algebraMap ℝ ℂ)) := by
  have h := (directed_cycle_attains_stochastic_sector (by decide : 2 ≤ 4)).2.1
  have phase : (2 * Real.pi * I / (4 : ℂ)) = (Real.pi / 2 : ℂ) * I := by ring
  change Complex.exp (2 * Real.pi * I / (4 : ℂ)) ∈ _ at h
  rw [phase, exp_pi_div_two_mul_I] at h; exact h
