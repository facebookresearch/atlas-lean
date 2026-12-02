/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.PairedScores

/-! Exact examples for trimming signed scores and taking pooled paired differences. -/

namespace MathlibExtTest.Probability.Statistics.PairedScores

open ProbabilityTheory ProbabilityTheory.PairedScores MathlibExt.Probability.FiniteProbability

-- A 20% fold trim removes -20, not the largest signed score. The remaining signed middle
-- scores are -1 and 3, so their median is 1 even though neither score equals it.
private theorem retained : retainedScores 1 [-20, -1, 3, 7, -2] = [-2, -1, 3, 7] := by
  norm_num [retainedScores, List.insertionSort_cons, List.orderedInsert_cons, List.take]

private theorem trimmed_median : trimmedMedian 1 [-20, -1, 3, 7, -2] = some 1 := by
  rw [trimmedMedian, retained]
  norm_num

private theorem trimmed_mean : trimmedMean 1 [-20, -1, 3, 7, -2] = some (7 / 4) := by
  rw [trimmedMean, retained]
  norm_num

-- Equal magnitudes at the cutoff: keep the earlier entry in the panel.
private theorem cutoff_tie : retainedScores 1 [(-5 : ℝ), 5, 1] = [-5, 1] := by
  norm_num [retainedScores, List.insertionSort_cons, List.orderedInsert_cons, List.take]

private theorem empty_panel : trimmedMedian 1 [9] = none ∧ trimmedMean 1 [9] = none := by
  simp [trimmedMedian, trimmedMean, retainedScores]

-- Here both samples vary, but their difference is constant: the covariance term cancels both variances.
private theorem constant_differences :
    pooledVariance ((![3, 5] : Fin 2 → ℝ) - ![1, 3]) ((0 : Fin 2 → ℝ) - 0) = 0 := by
  rw [pooledVariance_sub]
  norm_num [pooledCov, sxy, pooledVariance, MathlibExt.Probability.FiniteProbability.sampleMean_eq_sum_div,
    Fin.sum_univ_two]

end MathlibExtTest.Probability.Statistics.PairedScores
