/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Distributions.GaussianQuadraticLoss

/-! # A singular-covariance boundary for Gaussian quadratic loss -/

open MeasureTheory ProbabilityTheory WithLp Matrix

example (μ : EuclideanSpace ℝ (Fin 2)) (a : Fin 2 → ℝ) :
    (∫ x : EuclideanSpace ℝ (Fin 2), (ofLp x - a) ⬝ᵥ (1 : Matrix _ _ ℝ) *ᵥ (ofLp x - a)
      ∂multivariateGaussian μ 0) = (ofLp μ - a) ⬝ᵥ (ofLp μ - a) := by
  simpa using integral_quadraticLoss_multivariateGaussian μ Matrix.PosSemidef.zero 1 a
