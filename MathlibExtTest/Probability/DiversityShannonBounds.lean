/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import MathlibExt.Probability.DiversityShannonBounds

/-! # Tests for superpolynomial Shannon count and combined Shannon bounds -/

namespace MathlibExtTest.Probability.DiversityShannonBounds

open MathlibExt.Probability.DiversityStatisticsWanted

-- Superpolynomial growth applied to the concrete quadratic polynomial `X^2 + 1`.
example : Filter.Tendsto
    (fun N : ℕ => (shannonCount N : ℝ) / |(Polynomial.X ^ 2 + 1 : Polynomial ℝ).eval (N : ℝ)|)
    Filter.atTop Filter.atTop := by
  refine shannonCount_superpolynomial (Polynomial.X ^ 2 + 1) ?_
  intro h
  have h0 := congrArg (Polynomial.eval (0 : ℝ)) h
  norm_num at h0

-- Theorem 3 applied to the uniform two-cell vector `(1/2, 1/2)`.
example :
    let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    diversitySmin (diversityMmax 2 (∑ i, p i ^ 2)) ≤ -∑ i, p i * Real.log (p i) ∧
      -∑ i, p i * Real.log (p i) ≤ diversitySmax 2 (diversityMmin (∑ i, p i ^ 2)) :=
  diversitySmin_diversityMmax_le_shannon_le (by decide) ![1 / 2, 1 / 2]
    (fun i => by fin_cases i <;> norm_num) (by norm_num [Fin.sum_univ_two])
    ⟨0, 1, by decide, by norm_num, by norm_num⟩

-- Theorem 3 applied to the non-uniform three-cell vector `(1/2, 1/3, 1/6)`.
example :
    let p : Fin 3 → ℝ := ![1 / 2, 1 / 3, 1 / 6]
    diversitySmin (diversityMmax 3 (∑ i, p i ^ 2)) ≤ -∑ i, p i * Real.log (p i) ∧
      -∑ i, p i * Real.log (p i) ≤ diversitySmax 3 (diversityMmin (∑ i, p i ^ 2)) :=
  diversitySmin_diversityMmax_le_shannon_le (by decide) ![1 / 2, 1 / 3, 1 / 6]
    (fun i => by fin_cases i <;> norm_num) (by norm_num [Fin.sum_univ_three])
    ⟨0, 1, by decide, by norm_num, by norm_num⟩

end MathlibExtTest.Probability.DiversityShannonBounds
