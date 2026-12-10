/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.Bandit.TrackAndStopStatistic

/-!
# The Bernoulli pair statistic: examples

The statistic vanishes for an arm without observations, one success and one failure have fitted
likelihood `1 / 4`, and the likelihood bound and the ordering of a positive statistic are applied
to three successes and one failure against one success and three failures.
-/

namespace CSLibExtTest.MachineLearning.Bandit.TrackAndStopStatistic

open Cslib.MachineLearning.Bandit.TrackAndStop

-- An arm without observations gives the statistic `0`.
example (s f : ℕ) : pairStatistic 0 0 s f = 0 := by
  simp [pairStatistic]

-- One success and one failure have fitted likelihood `1 / 4`.
example : bernoulliMaxLik 1 1 = 1 / 4 := by
  norm_num [bernoulliMaxLik, empiricalMean]

-- The likelihood bound at the parameters `1 / 3 ≤ 1 / 2`.
example : Real.exp (pairStatistic 3 1 1 3) ≤
    bernoulliMaxLik 3 1 * bernoulliMaxLik 1 3 /
      (((1 / 3 : ℝ) ^ 3 * (1 - 1 / 3) ^ 1) * ((1 / 2 : ℝ) ^ 1 * (1 - 1 / 2) ^ 3)) :=
  exp_pairStatistic_le (by norm_num) (by norm_num) (by norm_num) 3 1 1 3

-- A positive statistic orders the empirical means.
example (h : 0 < pairStatistic 3 1 1 3) : (empiricalMean 1 3 : ℝ) < empiricalMean 3 1 :=
  (empiricalMean_lt_of_pairStatistic_pos h).2.2

end CSLibExtTest.MachineLearning.Bandit.TrackAndStopStatistic
