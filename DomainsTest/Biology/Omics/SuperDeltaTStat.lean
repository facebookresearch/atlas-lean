/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Omics.SuperDeltaTStat

/-! Numerical and boundary checks for pooled super-delta statistics. -/

namespace DomainsTest.Biology.Omics.SuperDeltaTStat

open Domains.Biology.Omics.SuperDeltaTStat ProbabilityTheory

private def groupA : Fin 2 → Fin 2 → ℝ := ![![3, 5], ![1, 1]]
private def groupB : Fin 2 → Fin 2 → ℝ := ![![0, 0], ![0, 0]]

-- Deltas (2,4) and (0,0) give pooled variance 1 and t = 3. The oracle is 4.
private theorem forward : pairT groupA groupB 0 1 = 3 := by
  norm_num [pairT, delta, twoSampleTStatistic, pooledVariance, groupA, groupB, Fin.sum_univ_two]

private theorem oracle : oracleT groupA groupB 0 0 0 = 4 := by
  norm_num [oracleT, twoSampleTStatistic, pooledVariance, groupA, groupB, Fin.sum_univ_two]

private theorem reversed : pairT groupA groupB 1 0 = -3 := by rw [pairT_swap, forward]

private theorem diagonal : pairT groupA groupB 1 1 = 0 := by simp

private theorem shift_control (a b : Fin 2 → ℝ) :
    pairT (shift groupA a) (shift groupB b) 0 1 = 3 := by rw [pairT_shift, forward]

private theorem corrected :
    oracleT (shift groupA ![10, -7]) (shift groupB ![-2, 11]) ![10, -7] ![-2, 11] 0 = 4 := by
  rw [oracleT_shift]
  norm_num [twoSampleTStatistic, pooledVariance, groupA, groupB, Fin.sum_univ_two]

-- Zero variance despite a nonzero contrast. Zero is only a totalized value.
private theorem zero_variance : pairT (![![4, 4], ![1, 1]] : Fin 2 → Fin 2 → ℝ) groupB 0 1 = 0 := by
  norm_num [pairT, delta, twoSampleTStatistic, pooledVariance, groupB, Fin.sum_univ_two]

-- No residual degrees of freedom when each group has just one replicate.
private theorem two_singletons (x y : Fin 2 → Fin 1 → ℝ) : pairT x y 0 1 = 0 := by
  simp [pairT, twoSampleTStatistic, pooledVariance]

-- A singleton in just one group does *not* force a zero statistic (one residual d.f.).
private theorem one_singleton : pairT (![![3], ![0]] : Fin 2 → Fin 1 → ℝ)
    (![![-1, 1], ![0, 0]] : Fin 2 → Fin 2 → ℝ) 0 1 = 3 / Real.sqrt 3 := by
  norm_num [pairT, delta, twoSampleTStatistic, pooledVariance, Fin.sum_univ_two]

private theorem exclude_self_and_repeats : referenceScores groupA groupB 0 [0, 1, 1] = [3] := by
  simp [referenceScores, forward]

-- A 20% fold trim removes -20, not the largest signed score. The remaining signed middle
-- scores are -1 and 3, so their median is 1 even though neither score equals it.
private theorem retained : retainedScores 1 [-20, -1, 3, 7, -2] = [-2, -1, 3, 7] := by
  norm_num [retainedScores, List.insertionSort_cons, List.orderedInsert_cons, List.take]

private theorem trimmed_median : foldTrimMedian 1 [-20, -1, 3, 7, -2] = some (Real.sqrt 2) := by
  rw [foldTrimMedian, retained]
  norm_num

private theorem trimmed_mean : foldTrimMean 1 [-20, -1, 3, 7, -2] = some (Real.sqrt 2 * (7 / 4)) := by
  rw [foldTrimMean, retained]
  norm_num

-- Equal magnitudes at the cutoff: keep the earlier entry in the panel.
private theorem cutoff_tie : retainedScores 1 [(-5 : ℝ), 5, 1] = [-5, 1] := by
  norm_num [retainedScores, List.insertionSort_cons, List.orderedInsert_cons, List.take]

-- The covariance term matters: target and reference both vary but their difference is constant.
private theorem covariance_control :
    pooledVariance (delta (![![3, 5], ![1, 3]] : Fin 2 → Fin 2 → ℝ) 0 1) (delta groupB 0 1) = 0 := by
  norm_num [pooledVariance, delta, groupB, Fin.sum_univ_two]

-- Centering a constant effect of +1 on every gene removes the entire signal.
private theorem centering_sign :
    (1 : ℝ) - MathlibExt.Probability.FiniteProbability.sampleMean (![1, 1] : Fin 2 → ℝ) = 0 := by
  norm_num [MathlibExt.Probability.FiniteProbability.sampleMean_eq_sum_div, Fin.sum_univ_two]

-- The leading scale away from equality is sqrt(s/(s+v)), not sqrt(v/(s+v)).
private theorem scale_orientation : (6 : ℝ) / (Real.sqrt (4 + 5) * 1) = 2 ∧
    Real.sqrt (4 / (4 + 5)) * (6 / (Real.sqrt 4 * 1)) = 2 := by
  have h : Real.sqrt 9 = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num [Real.sqrt_div, h]

private theorem empty_panel : foldTrimMedian 1 [9] = none := by simp [foldTrimMedian, retainedScores]

end DomainsTest.Biology.Omics.SuperDeltaTStat
