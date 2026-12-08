/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.NonCrossoverRate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the recombination-stratified estimator of the non-crossover rate

The two estimates on small counts; and on a genome of 10 base pairs with one meiosis, the rate of
a single tract of 3 base pairs is `3 / 10`, and that of two disjoint tracts of 2 and 4 base pairs
(mean length 3) is `2 · 3 / 10`.
-/

open MeasureTheory ProbabilityTheory Finset
open MathlibExt.Biology.PopulationGenetics.NonCrossoverRate

namespace MathlibExt.Biology.PopulationGenetics.NonCrossoverRateTest

/-- Three converted sites among four informative sites give the naive estimate `3 / 4`. -/
example : naiveEstimate 3 4 = 3 / 4 := by norm_num [naiveEstimate]

/-- With no informative site the naive estimate is `0`. -/
example : naiveEstimate 3 0 = 0 := by simp [naiveEstimate]

/-- Two bins of shares `1/4` and `3/4`, with one converted site among two in the first and none
among three in the second, give the stratified estimate `1/4 · 1/2 = 1/8`. -/
example : stratifiedEstimate ![1 / 4, 3 / 4] ![1, 0] ![2, 3] = 1 / 8 := by
  norm_num [stratifiedEstimate, Fin.sum_univ_two]

/-- One meiosis, with a single tract `{0, 1, 2}` on a genome of 10 base pairs: the rate is
`3 / 10`. -/
example : ncoRate ((uniformOn (Set.univ : Set (Fin 10))).prod (Measure.dirac ()))
    {p | p.1 ∈ ({0, 1, 2} : Finset (Fin 10))} = 3 / 10 := by
  have h := ncoRate_prod_eq_mul_div (G := 10) (Measure.dirac ()) (N := 1) (l := 3)
    (fun _ => ({0, 1, 2} : Finset (Fin 10))) (fun _ => MeasurableSet.of_discrete)
    (fun _ _ => {0, 1, 2}) (fun _ i j hij => absurd (Subsingleton.elim i j) hij)
    (fun _ => by decide) (fun _ => by norm_num)
  rw [h]
  norm_num

/-- One meiosis, with two disjoint tracts `{0, 1}` and `{5, 6, 7, 8}` (mean length 3) on a genome
of 10 base pairs: the rate is `2 · 3 / 10`, the converted fraction `6 / 10`. -/
example : ncoRate ((uniformOn (Set.univ : Set (Fin 10))).prod (Measure.dirac ()))
    {p | p.1 ∈ ({0, 1, 5, 6, 7, 8} : Finset (Fin 10))} = 6 / 10 := by
  have h := ncoRate_prod_eq_mul_div (G := 10) (Measure.dirac ()) (N := 2) (l := 3)
    (fun _ => ({0, 1, 5, 6, 7, 8} : Finset (Fin 10))) (fun _ => MeasurableSet.of_discrete)
    (fun _ => ![{0, 1}, {5, 6, 7, 8}])
    (fun _ i j hij => by
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · simp only [Function.onFun]; decide
      · simp only [Function.onFun]; decide
      · exact absurd rfl hij)
    (fun _ => by decide)
    (fun _ => by norm_num [Fin.sum_univ_two])
  rw [h]
  norm_num

end MathlibExt.Biology.PopulationGenetics.NonCrossoverRateTest
