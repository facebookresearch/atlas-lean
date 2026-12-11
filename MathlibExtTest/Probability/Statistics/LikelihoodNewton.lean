/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.LikelihoodNewton

/-! # Coordinate correction for a quadratic with negative curvature -/

open ProbabilityTheory.LikelihoodNewton

-- For a quadratic with scalar Hessian -1, the bias has the opposite sign from the
-- squared score. This tests the convention at a nonstationary fit, not just at a maximum.
example {ℓ : (Unit → ℝ) → ℝ} {θ : Unit → ℝ}
    (hg : score ℓ θ = fun _ => 3) (hH : scoreHessian ℓ θ = -1) : fitBias ℓ θ = -9 := by
  simp [fitBias, newtonCorrection, hg, hH, Matrix.neg_mulVec, dotProduct]
  <;> norm_num
