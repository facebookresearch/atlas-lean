/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExtTest.GameTheory.StrategicFormExercises.IndependentMixtures
import MathlibExt.GameTheory.NashCorrelatedBridge

/-!
# Week 8 exercises: correlation and obedience

Clients of `CorrelatedEquilibrium.IsCorrelatedEq`, `CorrelatedEquilibrium.switchGain`,
`CorrelatedEquilibrium.sum_mul_switchGain`, `CorrelatedEquilibrium.isCorrelatedEq_dirac`,
`NashCorrelatedBridge.isCorrelatedEq_productDist_of_isMixedNash`,
`CorrelatedEquilibrium.chickenCE_isCorrelatedEq` and
`CorrelatedEquilibrium.chickenCE_not_product`.

In the common-payoff coordination game both players get `1` when their actions match and `0`
otherwise. Correlated equilibria are stated in cost form: the cost is the negated utility.

## Exercises

* `diag_isCorrelatedEq`: the shared fair coin on the diagonal (`corrBelief`) is obedient.
* `antiDiag_isDistribution`, `antiDiag_marginals`, `antiDiag_gain`, `antiDiag_gain_filter`,
  `antiDiag_not_isCorrelatedEq`: opposite
  recommendations from an off-diagonal fair coin form a distribution with the same fair marginals,
  but a player told `0` gains `1/2` by switching to `1`, so the law is not obedient.
* `fair_isMixedNash`, `fair_isCorrelatedEq`: independent fair coins are a mixed Nash
  equilibrium, hence a correlated equilibrium.
* `fair_expected_payoff`, `diag_expected_payoff`: independent fair coins pay `1/2`; the shared
  diagonal coin pays `1`.
* `dirac_isCorrelatedEq`: the point mass at `(0,0)` is obedient, including for the action `1`
  that is recommended with probability `0`.
* `chicken_strict_containment`: a correlated equilibrium that is not a product law.
-/

namespace MathlibExtTest.GameTheory.StrategicFormExercises

open MathlibExt.GameTheory
open MathlibExt.GameTheory.MixedNashExistence
open MathlibExt.GameTheory.NoRegretDynamics (IsDistribution)
open MathlibExt.GameTheory.CorrelatedEquilibrium
open Convexity Finset

/-- Common-payoff coordination utilities: `1` when the actions match. -/
def coordPayoff (_ : Fin 2) (s : Fin 2 → Fin 2) : ℝ := if s 0 = s 1 then 1 else 0

/-- Coordination costs: negated utilities. -/
def coordCost (i : Fin 2) (s : Fin 2 → Fin 2) : ℝ := -coordPayoff i s

/-- **The shared diagonal coin is obedient.** -/
theorem diag_isCorrelatedEq : IsCorrelatedEq coordCost corrBelief 0 := by
  refine ⟨corrBelief_isDistribution, fun i j k => ?_⟩
  rw [sum_fin_two_profiles]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [corrBelief, switchGain, coordCost, coordPayoff, Function.update]

/-- Opposite recommendations: `(0,1)` and `(1,0)`, each with probability `1/2`. -/
noncomputable def antiDiag (s : Fin 2 → Fin 2) : ℝ := if s 0 = s 1 then 0 else 1 / 2

theorem antiDiag_isDistribution : IsDistribution antiDiag := by
  refine ⟨fun s => by unfold antiDiag; split_ifs <;> norm_num, ?_⟩
  rw [sum_fin_two_profiles]
  norm_num [antiDiag]

/-- The anti-diagonal law has the same fair marginals as the diagonal one. -/
theorem antiDiag_marginals (a : Fin 2) :
    antiDiag ![a, 0] + antiDiag ![a, 1] = 1 / 2 ∧ antiDiag ![0, a] + antiDiag ![1, a] = 1 / 2 := by
  fin_cases a <;> simp [antiDiag]

/-- Player `0`, told to play `0`, gains `1/2` in expectation by switching to `1`. -/
theorem antiDiag_gain : ∑ s, antiDiag s * switchGain coordCost 0 0 1 s = 1 / 2 := by
  rw [sum_fin_two_profiles]
  norm_num [antiDiag, switchGain, coordCost, coordPayoff, Function.update]

/-- The same gain as the recommendation-conditioned sum over the event `{s₀ = 0}`. -/
theorem antiDiag_gain_filter :
    ∑ s ∈ univ.filter (fun s : Fin 2 → Fin 2 => s 0 = 0),
      antiDiag s * (coordCost 0 s - coordCost 0 (Function.update s 0 1)) = 1 / 2 := by
  rw [← antiDiag_gain]
  exact (sum_mul_switchGain coordCost antiDiag 0 0 1).symm

/-- Negative client: the anti-diagonal law is not a correlated equilibrium. -/
theorem antiDiag_not_isCorrelatedEq : ¬ IsCorrelatedEq coordCost antiDiag 0 := by
  rintro ⟨-, h⟩
  have := h 0 0 1
  rw [antiDiag_gain] at this
  norm_num at this

/-- Independent fair coins form a mixed Nash equilibrium of the coordination game: each pure
action earns `1/2`. -/
theorem fair_isMixedNash : IsMixedNash coordPayoff (fun _ => fairCoin) := by
  rw [isMixedNash_iff_forall_pureExpectedPayoff_le]
  intro i a
  fin_cases i <;> fin_cases a <;>
    norm_num [pureExpectedPayoff, expectedPayoff, sum_fin_two_profiles, Fin.prod_univ_two,
      fairCoin, coordPayoff, StdSimplex.weights_single, Function.update]

/-- Hence their product law is a correlated equilibrium. -/
theorem fair_isCorrelatedEq :
    IsCorrelatedEq coordCost (productDist fun _ => fairCoin.weights) 0 :=
  NashCorrelatedBridge.isCorrelatedEq_productDist_of_isMixedNash fair_isMixedNash

/-- Independent fair coins coordinate with probability `1/2`. -/
theorem fair_expected_payoff :
    ∑ s, productDist (fun _ => fairCoin.weights) s * coordPayoff 0 s = 1 / 2 := by
  rw [sum_fin_two_profiles]
  norm_num [productDist, Fin.prod_univ_two, fairCoin, coordPayoff]

/-- The shared diagonal coin always coordinates. -/
theorem diag_expected_payoff : ∑ s, corrBelief s * coordPayoff 0 s = 1 := by
  rw [sum_fin_two_profiles]
  norm_num [corrBelief, coordPayoff]

/-- `(0,0)` is a pure Nash equilibrium of the coordination costs. -/
theorem coord_isPureNash : PotentialGame.IsPureNash coordCost ![0, 0] := by
  intro i a
  fin_cases i <;> fin_cases a <;> simp [coordCost, coordPayoff, Function.update]

/-- The point mass at `(0,0)` is obedient. Action `1` is recommended with probability `0`, and
its inequalities hold with every term zero. -/
theorem dirac_isCorrelatedEq :
    IsCorrelatedEq coordCost (fun s => if s = ![0, 0] then 1 else 0) 0 ∧
      ∀ k : Fin 2,
        ∑ s, (if s = ![0, 0] then (1 : ℝ) else 0) * switchGain coordCost 0 1 k s = 0 := by
  refine ⟨isCorrelatedEq_dirac coord_isPureNash, fun k => ?_⟩
  rw [sum_fin_two_profiles]
  simp [switchGain]

/-- Strict containment: Chicken has a correlated equilibrium whose `(stay, stay)` mass is not
the product of its marginals. -/
theorem chicken_strict_containment :
    IsCorrelatedEq chickenCost chickenCE 0 ∧
      chickenCE ![1, 1] ≠ (chickenCE ![1, 0] + chickenCE ![1, 1]) *
        (chickenCE ![0, 1] + chickenCE ![1, 1]) :=
  ⟨chickenCE_isCorrelatedEq, chickenCE_not_product⟩

end MathlibExtTest.GameTheory.StrategicFormExercises
