/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.LipschitzGaussianSmoothingError
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset MeasureTheory ProbabilityTheory
open scoped BigOperators

example := (lipschitz_gaussian_smoothing_error 2 1 (by norm_num) 0).2.2

/-- The second moment and the square-root bound on the first norm moment. -/
example : ∫ z : EuclideanSpace ℝ (Fin 3), ‖z‖ ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin 3)) = 3 := by
  simpa using integral_norm_sq_stdGaussian 3

example : ∫ z : EuclideanSpace ℝ (Fin 3), ‖z‖ ∂stdGaussian (EuclideanSpace ℝ (Fin 3)) ≤
    Real.sqrt 3 := by
  simpa using integral_norm_stdGaussian_le_sqrt 3

section NonzeroCentre

local notation "μ₂" => stdGaussian (EuclideanSpace ℝ (Fin 2))

/-- A nonzero centre in the plane. -/
noncomputable abbrev x₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1

/-- Upper bound at a nonzero centre with scale `2`. -/
example (f : EuclideanSpace ℝ (Fin 2) → ℝ) (hf : LipschitzWith 1 f) :
    |(∫ z, f (x₀ + (2 : ℝ) • z) ∂μ₂) - f x₀| ≤ 2 * ∫ z, ‖z‖ ∂μ₂ :=
  (lipschitz_gaussian_smoothing_error 2 2 (by norm_num) x₀).1 f hf

/-- Attainment at a nonzero centre with scale `2`. -/
example : ∃ f : EuclideanSpace ℝ (Fin 2) → ℝ, LipschitzWith 1 f ∧
    |(∫ z, f (x₀ + (2 : ℝ) • z) ∂μ₂) - f x₀| = 2 * ∫ z, ‖z‖ ∂μ₂ :=
  (lipschitz_gaussian_smoothing_error 2 2 (by norm_num) x₀).2.1

end NonzeroCentre

/-- Dimension zero with scale `1`: every 1-Lipschitz test has zero smoothing error. -/
example (x : EuclideanSpace ℝ (Fin 0)) (f : EuclideanSpace ℝ (Fin 0) → ℝ)
    (hf : LipschitzWith 1 f) :
    |(∫ z, f (x + (1 : ℝ) • z) ∂stdGaussian (EuclideanSpace ℝ (Fin 0))) - f x| = 0 := by
  obtain ⟨hb, -, hs⟩ := lipschitz_gaussian_smoothing_error 0 1 (by norm_num) x
  have := (hb f hf).trans (by simpa using hs)
  exact le_antisymm (by simpa using this) (abs_nonneg _)

/-- Dimension zero with scale `1`: attainment. -/
example (x : EuclideanSpace ℝ (Fin 0)) : ∃ f : EuclideanSpace ℝ (Fin 0) → ℝ, LipschitzWith 1 f ∧
    |(∫ z, f (x + (1 : ℝ) • z) ∂stdGaussian (EuclideanSpace ℝ (Fin 0))) - f x| =
      1 * ∫ z, ‖z‖ ∂stdGaussian (EuclideanSpace ℝ (Fin 0)) :=
  (lipschitz_gaussian_smoothing_error 0 1 (by norm_num) x).2.1

/-- Scale zero in dimension `3`: the bound and its attainment, with error bound `0 * E ‖Z‖`. -/
example (x : EuclideanSpace ℝ (Fin 3)) (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hf : LipschitzWith 1 f) :
    |(∫ z, f (x + (0 : ℝ) • z) ∂stdGaussian (EuclideanSpace ℝ (Fin 3))) - f x| ≤
      0 * ∫ z, ‖z‖ ∂stdGaussian (EuclideanSpace ℝ (Fin 3)) :=
  (lipschitz_gaussian_smoothing_error 3 0 le_rfl x).1 f hf

example (x : EuclideanSpace ℝ (Fin 3)) : ∃ f : EuclideanSpace ℝ (Fin 3) → ℝ, LipschitzWith 1 f ∧
    |(∫ z, f (x + (0 : ℝ) • z) ∂stdGaussian (EuclideanSpace ℝ (Fin 3))) - f x| =
      0 * ∫ z, ‖z‖ ∂stdGaussian (EuclideanSpace ℝ (Fin 3)) :=
  (lipschitz_gaussian_smoothing_error 3 0 le_rfl x).2.1
