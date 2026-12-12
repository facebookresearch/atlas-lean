/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.GeneralizedGeneticModelMax3
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open StatisticalGenetics.GeneticTrend ContingencyTable

-- Both recessive and dominant boundaries are included, in either allele direction.
example : OrderRestricted 1 2 ∧ OrderRestricted 2 2 ∧ OrderRestricted 1 (1 / 2) ∧
    OrderRestricted (1 / 2) (1 / 2) := by norm_num [OrderRestricted]

example : ¬ OrderRestricted 1 1 ∧ ¬ OrderRestricted 3 2 ∧ ¬ OrderRestricted (1 / 2) 2 := by
  norm_num [OrderRestricted]

-- The value is a risk ratio (2), not an odds ratio (3).
example : relativeRisk ![1, 1, 2] ![3, 1, 2] 1 = 2 := by norm_num [relativeRisk]

-- Three distinct squared test components on the same six-cell table.
example : genotypeZ ![0, 3, 1] ![3, 1, 0] 0 ^ 2 = 8 / 7 ∧
    genotypeZ ![0, 3, 1] ![3, 1, 0] (1 / 2) ^ 2 = 32 / 7 ∧
    genotypeZ ![0, 3, 1] ![3, 1, 0] 1 ^ 2 = 24 / 5 := by
  have hr : ∀ i, 0 ≤ (![0, 3, 1] : Fin 3 → ℝ) i := by intro i; fin_cases i <;> norm_num
  have hs : ∀ i, 0 ≤ (![3, 1, 0] : Fin 3 → ℝ) i := by intro i; fin_cases i <;> norm_num
  norm_num [genotypeZ, trendZ_sq hr hs, trendContrast, scoreProduct, Fin.sum_univ_three]

-- All three signed statistics are negative; the two-sided maximum is positive.
example : max3 ![1, 0, 0] ![0, 0, 1] = √2 := by
  norm_num [max3, genotypeZ, trendZ, trendContrast, scoreProduct, Fin.sum_univ_three]

-- When the heterozygotes are absent, both endpoint score vectors agree on the support.
example : scoreCorrelation ![3, 0, 3] ![0, 0, 1] ![0, 1, 1] = 1 := by
  rw [endpoint_scoreCorrelation]
  · norm_num
  · intro i; fin_cases i <;> norm_num
