/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.AssociationTests.MantelHaenszelIdentities
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open MathlibExt.Probability.Statistics.MantelHaenszel
open Domains.Biology.StatisticalGenetics.AssociationTests.MantelHaenszel
open WantedExt.Biology.StatisticalGenetics.MantelHaenszelWanted (countVariance)

-- Different stratum odds ratios combine with their actual denominator weights.
example : summaryOddsRatio (![4, 3] : Fin 2 → ℝ) ![2, 2] ![1, 2] ![3, 3] = 7 / 2 := by
  rw [summaryOddsRatio_eq_weighted (by decide)
    _ _ _ _ (by intro k; fin_cases k <;> norm_num) (by intro k; fin_cases k <;> norm_num)]
  norm_num [Fin.sum_univ_two]

-- The chi-square identity applies to a real table with positive fixed-margin variance.
example : summaryChiSquare (fun _ : Fin 1 => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1) = 0 := by
  rw [summaryChiSquare_eq_zero_iff _ _ _ _ (by intro k; norm_num)
    (by norm_num [Fin.sum_univ_one])
    (by norm_num [Fin.sum_univ_one, countVariance])]
  norm_num [summaryOddsRatio, Fin.sum_univ_one]

-- A single stratum with odds ratio six has a nonzero summary chi-square.
example :
    summaryChiSquare (fun _ : Fin 1 => 4) (fun _ => 2) (fun _ => 1) (fun _ => 3) ≠ 0 := by
  rw [ne_eq, summaryChiSquare_eq_zero_iff _ _ _ _ (by intro k; norm_num)
    (by norm_num [Fin.sum_univ_one])
    (by norm_num [Fin.sum_univ_one, countVariance])]
  norm_num [summaryOddsRatio, Fin.sum_univ_one]

#print axioms summaryOddsRatio_eq_weighted
#print axioms summaryChiSquare_eq_zero_iff
