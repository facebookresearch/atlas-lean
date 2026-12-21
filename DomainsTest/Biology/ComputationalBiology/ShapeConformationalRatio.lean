/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.ShapeConformationalRatio

/-!
# Tests for the Fisher-information bound for SHAPE conformational ratios
-/

open MathlibExt.Probability.Statistics.FisherInformation
open WantedExt.Biology.ShapeConformationalRatioWanted

namespace ShapeConformationalRatioTest

/-- The certified enclosure `|I(1/2) - 2.15| ≤ 0.005` gives the two-sided numerical bounds. -/
example : 2.145 ≤ information (1 / 2) ∧ information (1 / 2) ≤ 2.155 := by
  have h := shape_conformational_ratio_information_bound.{0}.2.2.1
  rw [abs_le] at h
  constructor <;> linarith [h.1, h.2]

/-- Four unpaired positions in structure A and none in B: the variance of a regular unbiased
estimator at `p = 1/2` is at least `1 / (2.155 * 4)`. -/
example (T : Sample 4 0 → ℝ) (hT : RegularEstimator 4 0 (1 / 2) T) :
    1 / (2.155 * ((4 + 0 : ℕ) : ℝ)) ≤
      ProbabilityTheory.variance T
        (lawOf (sampleReference 4 0) (sampleDensity 4 0) (1 / 2)) :=
  (shape_conformational_ratio_information_bound.{0}.2.2.2.2 4 0 (1 / 2) T (by norm_num)
    ⟨by norm_num, by norm_num⟩ hT).2.2.2 rfl |>.2.1

end ShapeConformationalRatioTest
