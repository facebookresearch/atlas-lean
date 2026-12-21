/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.ContingencyTrend
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open ContingencyTable

-- The middle column contributes to the contrast; the scores need not be monotone.
example : trendContrast ![0, 3, 1] ![3, 1, 0] ![0, -1, 1] = -4 := by
  norm_num [trendContrast_three]

-- Non-unit weights: the cross product is scaled by the square of the total mass.
example : scoreProduct ![3, 4, 1] ![0, 0, 1] ![0, 1, 1] = 3 := by
  norm_num [scoreProduct_three]

-- If all observations share one score the denominator vanishes.
example : trendZ ![0, 1, 0] ![0, 2, 0] ![3, -2, 6] = 0 := by
  norm_num [trendZ, scoreProduct, trendContrast, Fin.sum_univ_three]

-- Two independent single draws concentrated in opposite cells give contrast two.
open Finset ProbabilityTheory in
example : (∑ a ∈ piAntidiag univ (1 : ℕ), ∑ b ∈ piAntidiag univ (1 : ℕ),
    trendContrast (fun i ↦ (a i : ℝ)) (fun i ↦ (b i : ℝ)) ![0, 2] *
      multinomialReal 1 ![0, 1] a * multinomialReal 1 ![1, 0] b) = 2 := by
  rw [mean_trendContrast]
  · norm_num [Fin.sum_univ_two]
  · norm_num [Fin.sum_univ_two]
  · norm_num [Fin.sum_univ_two]
  · intro i; fin_cases i <;> norm_num
  · intro i; fin_cases i <;> norm_num
