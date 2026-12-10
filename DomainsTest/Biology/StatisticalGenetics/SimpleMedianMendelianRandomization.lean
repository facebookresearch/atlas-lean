/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.SimpleMedianMendelianRandomization

/-!
# Tests for the simple median Mendelian randomization estimator

* With no variants the estimator is `0`, by convention.
-/

namespace SimpleMedianMendelianRandomizationTest

open WantedExt.Biology.StatisticalGenetics.SimpleMedianMendelianRandomizationWanted

example (bX bY : Fin 0 → ℝ) : simpleMedianMREstimator bX bY = 0 := by
  simp [simpleMedianMREstimator, simpleMedian]

end SimpleMedianMendelianRandomizationTest
