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

-- The shape-one profile is positive everywhere on the open half-line. The totalized integral of
-- its divergent first moment must not let it qualify as a zero-mean stationary density.
example : ¬ IsAffineNoFluxEquilibrium (invGammaPDFReal 1 1) 0 0 1 1 := by
  intro h
  let F := fun x : ℝ => x * invGammaPDFReal 1 1 x
  have hpos (x : ℝ) (hx : 0 < x) : 0 < F x := by
    change 0 < x * invGammaPDFReal 1 1 x
    rw [invGammaPDFReal, ite_eq_left hx]
    exact mul_pos hx (mul_pos (mul_pos (div_pos (rpow_pos_of_pos one_pos _)
      (Gamma_pos_of_pos one_pos)) (rpow_pos_of_pos hx _)) (exp_pos _))
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioi 0)] F := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx using (hpos x hx).le
  have hsub : Ioo 1 2 ⊆ Function.support F ∩ Ioi 0 := fun x hx =>
    ⟨(hpos x (zero_lt_one.trans hx.1)).ne', zero_lt_one.trans hx.1⟩
  have hmass := (setIntegral_pos_iff_support_of_nonneg_ae hnonneg h.2.2.2.1).mpr
    (lt_of_lt_of_le (show 0 < volume (Ioo (1 : ℝ) 2) by norm_num [Real.volume_Ioo])
      (measure_mono hsub))
  exact (ne_of_gt hmass) h.2.2.1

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
