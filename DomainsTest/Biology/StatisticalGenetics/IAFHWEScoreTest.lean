/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.IAFHWEScoreTest
import Mathlib.Tactic.NormNum

@[expose] public section

open StatisticalGenetics.IAFHWE MathlibExt.Biology.StatisticalGenetics.PearsonLimit

-- The ancestry coefficients can put the raw frequency outside either endpoint.
example : clippedFrequency (1 / 10) ![1] ![-3] = 1 / 10 ∧
    clippedFrequency (1 / 10) ![1] ![3] = 9 / 10 := by
  norm_num [clippedFrequency, min_def, max_def, Fin.sum_univ_one]

-- An uninformative observation has score zero; ambiguity is not treated as an exact call.
example : individualScore (1 / 4) ![1, 1, 1] 0 = 0 ∧
    individualScore (1 / 4) ![1, 1 / 2, 0] 0 = 0 ∧
    individualScore (1 / 4) ![1, 0, 1] 0 = 3 / 5 := by
  norm_num [individualScore, likelihood, hweProb]

-- A noisy binary observation, with normalized likelihood columns, has non-unit null variance.
example :
    let L : Fin 2 → Fin 3 → ℝ := ![![1 / 2, 3 / 4, 2 / 3], ![1 / 2, 1 / 4, 1 / 3]]
    (∑ d, likelihood (1 / 3) (L d) 0 * individualScore (1 / 3) (L d) 0) = 0 ∧
      (∑ d, likelihood (1 / 3) (L d) 0 * individualScore (1 / 3) (L d) 0 ^ 2) = 2 / 85 := by
  norm_num [Fin.sum_univ_two, individualScore, likelihood, hweProb]

-- Individuals with different allele frequencies and different genotype likelihoods.
example : scoreStatistic ![1 / 4, 1 / 2] ![![1, 0, 1], ![0, 1, 0]] = 2 / 17 := by
  norm_num [scoreStatistic, score, individualScore, likelihood, hweProb, Fin.sum_univ_two]

-- Counts (2,0,1) have fitted frequency 1/3. RUTH uses observed information 9/2,
-- while the unadjusted Pearson test uses expected information 3.
example : scoreStatistic (fun _ : Fin 3 => 1 / 3) (fun i => exactCall (![0, 0, 2] i)) = 2 ∧
    hweStat 3 ![2, 0, 1] = 3 := by
  norm_num [scoreStatistic, score, individualScore, likelihood, exactCall, Fin.sum_univ_three,
    hweStat, ProbabilityTheory.pearsonStatistic, alleleFreqHat, hweProb]

-- A monomorphic hard call at its matching endpoint carries no information.
example : scoreStatistic (fun _ : Fin 1 => 0) (fun _ => exactCall 0) = 0 := by
  simp [scoreStatistic, score, individualScore]
