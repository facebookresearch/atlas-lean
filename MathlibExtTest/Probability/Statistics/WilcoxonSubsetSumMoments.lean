/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.WilcoxonSubsetSumMoments
import Mathlib.Tactic.Linarith

open MathlibExt.Probability.Statistics.WilcoxonSubsetSumMoments

namespace MathlibExtTest.Probability.Statistics.WilcoxonSubsetSumMoments

-- The subsets of `{1, 2, 3}` have sums `0, 1, 2, 3, 3, 4, 5, 6`.
example : subsetSumCount 3 3 = 2 := by decide

-- The symmetry `c_3(t) = c_3(6 - t)` at `t = 1` and `t = 3`.
example : subsetSumCount 3 1 = subsetSumCount 3 5 :=
  (subsetSum_moments_symm 3).2.2 1 (by norm_num)

example : subsetSumCount 3 3 = subsetSumCount 3 (3 * (3 + 1) / 2 - 3) :=
  (subsetSum_moments_symm 3).2.2 3 (by norm_num)

-- For `n = 3` the mean is `3 * 4 / 4 = 3` and the variance is `3 * 4 * 7 / 24 = 7 / 2`.
example : (∑ S : Finset (Fin 3), ((∑ j ∈ S, ((j : ℕ) + 1) : ℕ) : ℝ)) / (2 : ℝ) ^ 3 = 3 := by
  have h := (subsetSum_moments_symm 3).1
  push_cast at h ⊢
  linarith

example : (∑ S : Finset (Fin 3), (((∑ j ∈ S, ((j : ℕ) + 1) : ℕ) : ℝ) - 3 * (3 + 1) / 4) ^ 2) /
    (2 : ℝ) ^ 3 = 7 / 2 := by
  have h := (subsetSum_moments_symm 3).2.1
  push_cast at h ⊢
  linarith

-- The empty ground set has the single subset `∅` with sum `0`.
example : subsetSumCount 0 0 = 1 := by decide

end MathlibExtTest.Probability.Statistics.WilcoxonSubsetSumMoments
