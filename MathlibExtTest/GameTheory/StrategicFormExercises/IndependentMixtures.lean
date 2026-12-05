/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExtTest.GameTheory.StrategicFormExercises.BeliefsAndBestReplies
import MathlibExt.GameTheory.MixedPayoffComputations

/-!
# Week 5 exercises: independent mixtures and finite expectation

Clients of `MixedNashExistence.expectedPayoff`, `MixedNashExistence.expectedPayoff_single`,
`MixedNashExistence.expectedPayoff_update_eq_sum`, `MixedNashExistence.expectedPayoff_eq_sum`,
`MixedNashExistence.expectedPayoff_neg`, `CorrelatedEquilibrium.productDist` and
`CorrelatedEquilibrium.isDistribution_productDist`.

The row player plays T (action `0`) with probability `1/4` and the column player plays L
(action `0`) with probability `2/3`, independently, in the week-one prisoner's dilemma.

## Exercises

* `indep_isDistribution`: the product weights form a probability distribution on profiles.
* `indep_mass_TL`: the profile `(T,L)` has mass `1/4 · 2/3 = 1/6`.
* `pd_expectedPayoff_indep`: the row player's expected utility, summed over all four cells,
  is `11/4`.
* `pd_pureExpectedPayoff_indep`, `pd_expectedPayoff_indep_eq_average`: the same value as the
  `1/4, 3/4` average of the pure-action values `2` and `3`.
* `pd_expectedPayoff_update`: expected utility is affine in the deviating player's mixture.
* `pd_expectedPayoff_dirac`: at point masses the expectation is the table entry.
* `pd_expectedCost_indep`: negating utilities negates the expectation.
* `corrBelief_marginals`, `fair_productDist_diag`, `corrBelief_diag_ne_fair_product`: the
  diagonal fair joint law has fair marginals but puts mass `1/2`, not `1/4`, on `(0,0)`.
-/

namespace MathlibExtTest.GameTheory.StrategicFormExercises

open MathlibExt.GameTheory
open MathlibExt.GameTheory.StrategicGame
open MathlibExt.GameTheory.MixedNashExistence
open MathlibExt.GameTheory.NoRegretDynamics (IsDistribution)
open MathlibExt.GameTheory.CorrelatedEquilibrium (productDist isDistribution_productDist)
open Convexity

/-- The two-action mixture playing action `0` with probability `p`. -/
noncomputable def coin (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) : StdSimplex ℝ (Fin 2) :=
  StdSimplex.duple 0 1 (s := p) (t := 1 - p) h0 (by linarith) (by ring)

@[simp] theorem coin_weights_zero (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    (coin p h0 h1).weights 0 = p := by
  simp [coin]

@[simp] theorem coin_weights_one (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    (coin p h0 h1).weights 1 = 1 - p := by
  simp [coin]

/-- Row plays T with probability `1/4`; column plays L with probability `2/3`. -/
noncomputable def indepProfile : Fin 2 → StdSimplex ℝ (Fin 2) :=
  ![coin (1 / 4) (by norm_num) (by norm_num), coin (2 / 3) (by norm_num) (by norm_num)]

/-- The product weights of independent mixtures form a distribution on pure profiles. -/
theorem indep_isDistribution : IsDistribution (productDist fun i => (indepProfile i).weights) :=
  isDistribution_productDist (fun i a => (indepProfile i).weights_nonneg a)
    (fun i => (indepProfile i).total_of_fintype)

/-- The mass of `(T,L)` is `1/6`. -/
theorem indep_mass_TL : productDist (fun i => (indepProfile i).weights) ![0, 0] = 1 / 6 := by
  simp [productDist, Fin.prod_univ_two, indepProfile]
  norm_num

/-- **Expectation by all cells.** `1/6 · 3 + 1/12 · 0 + 1/2 · 4 + 1/4 · 1 = 11/4`. -/
theorem pd_expectedPayoff_indep :
    expectedPayoff prisonersDilemma.payoff indepProfile 0 = 11 / 4 := by
  simp [expectedPayoff, sum_fin_two_profiles, Fin.prod_univ_two, indepProfile, prisonersDilemma,
    pdTable]
  norm_num

/-- Against the column mixture, C earns `2/3 · 3 = 2` and D earns `2/3 · 4 + 1/3 · 1 = 3`. -/
theorem pd_pureExpectedPayoff_indep :
    pureExpectedPayoff prisonersDilemma.payoff indepProfile 0 0 = 2 ∧
      pureExpectedPayoff prisonersDilemma.payoff indepProfile 0 1 = 3 := by
  constructor <;>
    norm_num [pureExpectedPayoff, expectedPayoff, sum_fin_two_profiles, Fin.prod_univ_two,
      indepProfile, prisonersDilemma, pdTable, StdSimplex.weights_single, Function.update]

/-- The cell sum agrees with the average of the pure-action values. -/
theorem pd_expectedPayoff_indep_eq_average :
    expectedPayoff prisonersDilemma.payoff indepProfile 0 = 1 / 4 * 2 + 3 / 4 * 3 := by
  rw [expectedPayoff_eq_sum, Fin.sum_univ_two, pd_pureExpectedPayoff_indep.1,
    pd_pureExpectedPayoff_indep.2]
  simp [indepProfile]
  norm_num

/-- **Affine in the deviator's mixture.** Replacing the row mixture by any `τ` gives
`τ(C) · 2 + τ(D) · 3`. -/
theorem pd_expectedPayoff_update (τ : StdSimplex ℝ (Fin 2)) :
    expectedPayoff prisonersDilemma.payoff (Function.update indepProfile 0 τ) 0 =
      τ.weights 0 * 2 + τ.weights 1 * 3 := by
  rw [expectedPayoff_update_eq_sum, Fin.sum_univ_two, pd_pureExpectedPayoff_indep.1,
    pd_pureExpectedPayoff_indep.2]

/-- At point masses on `(D,D)` the expected utility is the table entry `1`. -/
theorem pd_expectedPayoff_dirac :
    expectedPayoff prisonersDilemma.payoff (fun j => StdSimplex.single (![1, 1] j)) 0 = 1 := by
  rw [expectedPayoff_single]
  simp [prisonersDilemma, pdTable]

/-- The expected cost is the negated expected utility. -/
theorem pd_expectedCost_indep :
    expectedPayoff prisonersDilemma.cost indepProfile 0 = -(11 / 4) := by
  rw [← pd_expectedPayoff_indep, ← expectedPayoff_neg]
  rfl

/-- The fair coin. -/
noncomputable def fairCoin : StdSimplex ℝ (Fin 2) := coin (1 / 2) (by norm_num) (by norm_num)

/-- The diagonal fair joint law `corrBelief` has fair marginals. -/
theorem corrBelief_marginals (a : Fin 2) :
    corrBelief ![a, 0] + corrBelief ![a, 1] = 1 / 2 ∧
      corrBelief ![0, a] + corrBelief ![1, a] = 1 / 2 := by
  fin_cases a <;> simp [corrBelief]

/-- Independent fair coins put mass `1/4` on `(0,0)`. -/
theorem fair_productDist_diag :
    productDist (fun _ : Fin 2 => fairCoin.weights) ![0, 0] = 1 / 4 := by
  simp [productDist, Fin.prod_univ_two, fairCoin]
  norm_num

/-- Negative client: the diagonal fair joint law puts mass `1/2` on `(0,0)`, so it is not the
independent law with the same marginals. -/
theorem corrBelief_diag_ne_fair_product :
    corrBelief ![0, 0] = 1 / 2 ∧
      corrBelief ![0, 0] ≠ productDist (fun _ : Fin 2 => fairCoin.weights) ![0, 0] := by
  rw [fair_productDist_diag]
  norm_num [corrBelief]

end MathlibExtTest.GameTheory.StrategicFormExercises
