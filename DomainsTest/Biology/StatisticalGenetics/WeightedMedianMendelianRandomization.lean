/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.WeightedMedianMendelianRandomization

/-!
# Tests for the weighted median Mendelian randomization estimator

* With a single estimate the interpolant is constant at that estimate.
-/

namespace WeightedMedianMendelianRandomizationTest

open WantedExt.Biology.StatisticalGenetics.WeightedMedianMendelianRandomizationWanted

example (x w : Fin 1 → ℝ) (t : ℝ) : weightedMedianInterpolant x w t = x 0 := by
  simp [weightedMedianInterpolant]

end WeightedMedianMendelianRandomizationTest
