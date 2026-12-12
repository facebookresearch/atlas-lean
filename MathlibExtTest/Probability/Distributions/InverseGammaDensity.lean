/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Distributions.InverseGammaDensity

/-! # Tests for the inverse-gamma density and boundary current -/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set

example : invGammaPDFReal 3 2 0 = 0 ∧ invGammaPDFReal 3 2 (-1) = 0 := by
  norm_num [invGammaPDFReal]

example : invGammaPDFReal 3 2 1 = 4 * exp (-2) := by
  norm_num [invGammaPDFReal, show (3 : ℝ) = (2 : ℕ) + 1 by norm_num, Gamma_nat_eq_factorial]

example : (∫ x in Ioi 0, x * invGammaPDFReal 3 6 x) = 3 := by
  have h := (isAffineNoFluxEquilibrium_invGammaPDFReal (a := 3) (b := 6) (by norm_num)
    (by norm_num) 1).2.2.1
  norm_num at h ⊢
  exact h

example {f : ℝ → ℝ} (hf : IsAffineNoFluxEquilibrium f 1 2 2 1) :
    EqOn f (invGammaPDFReal 3 2) (Ioi 0) := by
  have hg := isAffineNoFluxEquilibrium_invGammaPDFReal (a := 3) (b := 2) (by norm_num)
    (by norm_num) 1
  norm_num at hg
  apply hf.eqOn hg one_ne_zero
  intro x hx
  simp only [invGammaPDFReal, ite_eq_left hx]
  positivity

example : HasDerivAt (fun y => y ^ 2 * invGammaPDFReal 3 2 y) 0 0 := by
  simpa [invGammaPDFReal] using
    (hasDerivAt_sq_mul_invGammaPDFReal (a := 3) (b := 2) (x := 0) (by norm_num) le_rfl)
