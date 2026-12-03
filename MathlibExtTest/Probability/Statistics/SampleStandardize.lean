/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.SampleStandardize
import Mathlib.Tactic.NormNum.RealSqrt

/-! # Numerical and boundary tests for sample standardization -/

namespace MathlibExtTest.Probability.Statistics.SampleStandardize

open Matrix MathlibExt.Probability.FiniteProbability

-- Six entries with mean 10 and sum of squared deviations 20: the sample deviation is 2.
-- Scaling the two columns independently would instead make them identical.
example : sampleZScoreMatrix (!![9, 7; 10, 10; 11, 13] : Matrix (Fin 3) (Fin 2) ℝ) =
    !![-1/2, -3/2; 0, 0; 1/2, 3/2] := by
  ext g k
  fin_cases g <;> fin_cases k <;>
    norm_num [sampleZScoreMatrix, sampleZScore, sampleVarUnbiased_eq_sum_div, sampleMean_eq_sum_div,
      Function.uncurry, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two]

example : sampleZScore (![4, 7, 10] : Fin 3 → ℝ) = ![-1, 0, 1] := by
  funext i
  fin_cases i <;> norm_num [sampleZScore, sampleVarUnbiased_eq_sum_div, sampleMean_eq_sum_div,
    Fin.sum_univ_three]

example : sampleZScore (![10, 7, 4] : Fin 3 → ℝ) = ![1, 0, -1] := by
  funext i
  fin_cases i <;> norm_num [sampleZScore, sampleVarUnbiased_eq_sum_div, sampleMean_eq_sum_div,
    Fin.sum_univ_three]

-- The column means differ: one global center preserves the between-column offset.
example : sampleZScoreMatrix (!![0, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) 0 0 < 0 := by
  norm_num [sampleZScoreMatrix, sampleZScore, sampleVarUnbiased_eq_sum_div, sampleMean_eq_sum_div,
    Function.uncurry, Fintype.sum_prod_type, Fin.sum_univ_two]

-- A singleton has zero sample deviation, rather than an infinite or undefined score.
example (a : ℝ) : sampleZScore (fun _ : Fin 1 ↦ a) = 0 := by
  funext i
  simp [sampleZScore, sampleVarUnbiased_eq_sum_div]

end MathlibExtTest.Probability.Statistics.SampleStandardize
