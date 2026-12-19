/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.PolygenicTransmissionDisequilibrium

/-! # Tests for the polygenic transmission disequilibrium test -/

open MathlibExt.Probability.FiniteProbability (sampleMean sampleVarUnbiased sampleMean_eq_sum_div
  sampleVarUnbiased_eq_sum_div)
open Domains.Biology.StatisticalGenetics.PolygenicTransmissionDisequilibrium

namespace DomainsTest.Biology.StatisticalGenetics.PolygenicTransmissionDisequilibrium

-- Three families whose parents both score `0`, `1` and `2`: the mid-parent scores `0, 1, 2` have
-- sample variance `((0 - 1) ^ 2 + 0 ^ 2 + (2 - 1) ^ 2) / 2 = 1`.
example :
    sampleVarUnbiased (fun j : Fin 3 => (![0, 1, 2] j + ![0, 1, 2] j) / 2 : Fin 3 → ℝ) = 1 := by
  norm_num [sampleVarUnbiased_eq_sum_div, sampleMean_eq_sum_div, Fin.sum_univ_three]

-- With children scoring `0, 2, 4` the deviations are `0, 1, 2`, with mean `1` and sample
-- standard deviation `1`, so the statistic is `1 / (1 / √3) = √3`.
example : ptdtDeviation ![0, 2, 4] ![0, 1, 2] ![0, 1, 2] = ![0, 1, 2] := by
  funext i
  fin_cases i <;>
    norm_num [ptdtDeviation, sampleVarUnbiased_eq_sum_div, sampleMean_eq_sum_div,
      Fin.sum_univ_three]

example : ptdtStatistic ![0, 2, 4] ![0, 1, 2] ![0, 1, 2] = √3 := by
  have hD : ptdtDeviation ![0, 2, 4] ![0, 1, 2] ![0, 1, 2] = ![0, 1, 2] := by
    funext i
    fin_cases i <;>
      norm_num [ptdtDeviation, sampleVarUnbiased_eq_sum_div, sampleMean_eq_sum_div,
        Fin.sum_univ_three]
  rw [ptdtStatistic, hD]
  norm_num [sampleVarUnbiased_eq_sum_div, sampleMean_eq_sum_div, Fin.sum_univ_three]

-- Doubling every score doubles the differences and the standard deviation of the mid-parent
-- scores alike, and leaves the statistic unchanged.
example : ptdtStatistic ![0, 4, 8] ![0, 2, 4] ![0, 2, 4] = √3 := by
  rw [ptdtStatistic_eq_of_sampleVarUnbiased_ne_zero _ _ _
    (by norm_num [sampleVarUnbiased_eq_sum_div, sampleMean_eq_sum_div, Fin.sum_univ_three])]
  have h4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num [sampleVarUnbiased_eq_sum_div, sampleMean_eq_sum_div, Fin.sum_univ_three, h4]

-- Children scoring below their parents give a negative statistic.
example : ptdtStatistic ![0, 0, 0] ![0, 1, 2] ![0, 1, 2] = -√3 := by
  rw [ptdtStatistic_eq_of_sampleVarUnbiased_ne_zero _ _ _
    (by norm_num [sampleVarUnbiased_eq_sum_div, sampleMean_eq_sum_div, Fin.sum_univ_three])]
  norm_num [sampleVarUnbiased_eq_sum_div, sampleMean_eq_sum_div, Fin.sum_univ_three]

-- When the mid-parent scores are all equal, every deviation and the statistic are `0`, whatever
-- the children score.
example : ptdtDeviation ![0, 3] ![1, 1] ![1, 1] = 0 := by
  funext i
  fin_cases i <;> norm_num [ptdtDeviation, sampleVarUnbiased_eq_sum_div, sampleMean_eq_sum_div]

example : ptdtStatistic ![0, 3] ![1, 1] ![1, 1] = 0 :=
  ptdtStatistic_of_sampleVarUnbiased_eq_zero _ _ _
    (by norm_num [sampleVarUnbiased_eq_sum_div, sampleMean_eq_sum_div])

-- A single family: the sample variance of one mid-parent score is `0`, so the statistic is `0`.
example (c m f : Fin 1 → ℝ) : ptdtStatistic c m f = 0 :=
  ptdtStatistic_of_sampleVarUnbiased_eq_zero _ _ _
    (by simp [sampleVarUnbiased_eq_sum_div, sampleMean_eq_sum_div])

-- Deviations that are all equal and nonzero have sample standard deviation `0`, and the
-- statistic is then `0` by the convention `x / 0 = 0`.
example : ptdtStatistic ![1, 2] ![0, 1] ![0, 1] = 0 := by
  rw [ptdtStatistic_eq_of_sampleVarUnbiased_ne_zero _ _ _
    (by norm_num [sampleVarUnbiased_eq_sum_div, sampleMean_eq_sum_div])]
  norm_num [sampleVarUnbiased_eq_sum_div, sampleMean_eq_sum_div]

end DomainsTest.Biology.StatisticalGenetics.PolygenicTransmissionDisequilibrium
