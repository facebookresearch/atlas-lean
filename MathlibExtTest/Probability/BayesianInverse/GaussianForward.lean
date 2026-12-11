/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BayesianInverse.GaussianForward

/-! A single-atom Gaussian prior remains concentrated at the atom, even with nonzero misfit. -/

open MeasureTheory MathlibExt.Probability.BayesianInverse

example (y : ℝ) : posterior (Measure.dirac (0 : ℝ)) (fun p ↦ ‖y - p‖ ^ 2) = Measure.dirac 0 := by
  classical
  ext s hs
  rw [posterior, withDensity_apply _ hs, restrict_dirac]
  by_cases h : (0 : ℝ) ∈ s <;> simp [normalizer, h]

example : IsProbabilityMeasure (posterior (Measure.dirac (0 : ℝ)) (fun _ ↦ ‖(2 : ℝ) - 0‖ ^ 2)) :=
  ((gaussian_squaredMisfit_wellPosed (Measure.dirac (0 : ℝ)) (G := fun _ ↦ (0 : ℝ))
    (fun _ _ ↦ ⟨0, fun _ ↦ by simpa only [norm_zero] using (Real.exp_pos _).le⟩)
    (fun _ _ ↦ ⟨0, (LipschitzWith.const _).lipschitzOnWith⟩)).1 2).2

-- With identity covariance the exponent is half the Euclidean squared residual.
example (x : EuclideanSpace ℝ (Fin 2)) :
    ‖gaussianPrecisionFactor (1 : Matrix (Fin 2) (Fin 2) ℝ) x‖ ^ 2 = ‖x‖ ^ 2 / 2 := by
  rw [norm_gaussianPrecisionFactor_sq Matrix.PosDef.one, EuclideanSpace.real_norm_sq_eq]
  simp [dotProduct, pow_two]
