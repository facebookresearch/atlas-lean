/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Distributions.GaussianMeanError

@[expose] public section

open MeasureTheory ProbabilityTheory

-- A nonconstant, linearly growing weight has zero curvature and exactly its central mean.
example (y : ℝ) (v : NNReal) : (∫ z : ℝ, z ∂gaussianReal y v) = y := by
  have h := gaussianReal_integrable_mean_error (w := fun z : ℝ => z) differentiable_id
    (by simp) (M := 0) (by simp) y v
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (h.2.trans_eq (zero_mul _)) (abs_nonneg _)))
