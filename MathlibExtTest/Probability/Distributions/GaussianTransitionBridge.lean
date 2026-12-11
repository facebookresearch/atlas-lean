/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Distributions.GaussianTransitionBridge

@[expose] public section

open MeasureTheory ProbabilityTheory

-- Unequal variances, and a nonzero displacement.
example : ∫ z : ℝ, gaussianPDFReal z 2 5 * gaussianPDFReal 1 1 z =
    gaussianPDFReal 1 3 5 := by
  rw [integral_gaussianPDFReal_transition (u := 1) (v := 2) (by norm_num) (by norm_num)]
  norm_num

-- A nonconstant, linearly growing weight has zero curvature and exactly its central mean.
example (y : ℝ) (v : NNReal) : (∫ z : ℝ, z ∂gaussianReal y v) = y := by
  have h := gaussianReal_integrable_mean_error (w := fun z : ℝ => z) differentiable_id
    (by simp) (M := 0) (by simp) y v
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (h.2.trans_eq (zero_mul _)) (abs_nonneg _)))

-- A zero-variance Lebesgue density cannot be treated like a positive-variance transition.
example : (∫ z : ℝ, gaussianPDFReal z 0 0 * gaussianPDFReal 0 1 z) < gaussianPDFReal 0 1 0 := by
  simpa using gaussianPDFReal_pos 0 1 0 one_ne_zero
