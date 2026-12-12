/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Distributions.PoissonHellinger

/-! Boundary checks for the order-Hellinger transform. -/

@[expose] public section

open ProbabilityTheory Real
open scoped NNReal

-- Comparing a point mass at zero with a Poisson law only sees the zero-count atom.
example (u : ℝ≥0) (t : Set.Ioo (0 : ℝ) 1) :
    ∑' k : ℕ, (poissonMeasure 0).real {k} ^ (t : ℝ) *
      (poissonMeasure u).real {k} ^ (1 - (t : ℝ)) = exp (-((1 - (t : ℝ)) * u)) := by
  simpa [Real.zero_rpow t.2.1.ne'] using
    (hasSum_poissonMeasure_hellinger_exp 0 u t 0 0).tsum_eq

end
