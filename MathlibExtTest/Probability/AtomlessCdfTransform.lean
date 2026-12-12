/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.AtomlessCdfTransform

open MeasureTheory ProbabilityTheory Set

-- Plateaus of the cdf are allowed; neither endpoint of the rank interval carries mass.
example (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    μ.map (cdf μ) ({0, 1} : Set ℝ) = 0 := by
  rw [map_cdf_of_noAtoms]
  exact (show ({0, 1} : Set ℝ).Finite by simp).measure_zero _
