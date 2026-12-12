/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.GaussianLinearCombination

/-!
# Tests for linear combinations of independent standard Gaussians

The coordinates of the product of two standard Gaussian laws are independent standard normals;
`3 Z₀ + 4 Z₁` has the law `N(0, 25)` (`‖(3, 4)‖ = 5`), and a combination with zero coefficients is
the point mass at `0`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.Distributions.GaussianLinearCombination

namespace MathlibExtTest.Probability.Distributions.GaussianLinearCombination

private noncomputable abbrev P : Measure (Fin 2 → ℝ) := Measure.pi fun _ => gaussianReal 0 1

private lemma coordinates_hasLaw (k : Fin 2) :
    HasLaw (fun ω : Fin 2 → ℝ => ω k) (gaussianReal 0 1) P :=
  ⟨(measurable_pi_apply k).aemeasurable,
    (measurePreserving_eval (fun _ : Fin 2 => gaussianReal 0 1) k).map_eq⟩

private lemma coordinates_indep : iIndepFun (fun (k : Fin 2) (ω : Fin 2 → ℝ) => ω k) P :=
  iIndepFun_pi (fun _ => aemeasurable_id)

/-- `3 Z₀ + 4 Z₁` has the law `N(0, 25)`. -/
example : HasLaw (fun ω : Fin 2 → ℝ => 3 * ω 0 + 4 * ω 1) (gaussianReal 0 25) P := by
  have h := hasLaw_sum_mul_gaussianReal P (fun (k : Fin 2) (ω : Fin 2 → ℝ) => ω k)
    coordinates_hasLaw coordinates_indep ![3, 4]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  norm_num at h
  exact h

/-- With zero coefficients the combination is the point mass at `0`. -/
example : HasLaw (fun ω : Fin 2 → ℝ => ∑ k, (0 : ℝ) * ω k) (Measure.dirac 0) P := by
  have h := hasLaw_sum_mul_gaussianReal P (fun (k : Fin 2) (ω : Fin 2 → ℝ) => ω k)
    coordinates_hasLaw coordinates_indep 0
  simpa [gaussianReal_zero_var] using h

end MathlibExtTest.Probability.Distributions.GaussianLinearCombination
