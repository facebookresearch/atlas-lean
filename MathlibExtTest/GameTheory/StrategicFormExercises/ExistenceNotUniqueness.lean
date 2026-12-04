/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExtTest.GameTheory.StrategicFormExercises.IndependentMixtures
import MathlibExt.GameTheory.MatchingPennies
import MathlibExt.GameTheory.TwoByTwo
import MathlibExt.GameTheory.MixedNashExistence

/-!
# Week 7 exercises: existence is not uniqueness

Clients of `MixedNashExistence.exists_isMixedNash`,
`MathlibExt.Analysis.Convex.BrouwerFixedPoint.exists_fixedPoint`,
`MathlibExt.GameTheory.matchingPennies_no_pure_nash_unique_mixed_nash`,
`TwoByTwo.isBimatrixNash_const` and `CorrelatedEquilibrium.isDistribution_productDist`.

## Exercises

* `pd_exists_isMixedNash`, `thresholdGame_exists_isMixedNash`: Nash's theorem applied to the
  week-one and week-two games.
* `interval_exists_fixedPoint`: Brouwer's theorem on `[0,1]` for `x ↦ 1 - x`.
* `matchingPennies_not_isNash`, `matchingPennies_unique_isMixedNash`,
  `matchingPennies_isMixedNash_half`: no pure equilibrium; exactly one mixed equilibrium, the
  half-half mix.
* `expectedPayoff_const`, `const_isMixedNash`, `const_not_unique_isMixedNash`: in a
  constant-payoff game every mixed profile is an equilibrium, so equilibria need not be unique.
* `const_isBimatrixNash`: the same in two-by-two bimatrix form.
* `stdSimplex_empty_isEmpty`, `no_mixedProfile_of_isEmpty`: with an empty action set there is
  no unit-mass vector, so no mixed profile at all; the nonemptiness hypothesis of Nash's theorem
  is needed.
-/

namespace MathlibExtTest.GameTheory.StrategicFormExercises

open MathlibExt.GameTheory
open MathlibExt.GameTheory.StrategicGame
open MathlibExt.GameTheory.MixedNashExistence
open MathlibExt.GameTheory.CorrelatedEquilibrium (productDist isDistribution_productDist)
open Convexity

/-- The prisoner's dilemma has a mixed Nash equilibrium (Nash's theorem). -/
theorem pd_exists_isMixedNash :
    ∃ σ : Fin 2 → StdSimplex ℝ (Fin 2), IsMixedNash prisonersDilemma.payoff σ :=
  exists_isMixedNash _

instance (i : Fin 2) : Nonempty (RowColAct i) := ⟨⟨0, by fin_cases i <;> decide⟩⟩

/-- Every threshold game, with three rows and two columns, has a mixed Nash equilibrium. -/
theorem thresholdGame_exists_isMixedNash (c : ℝ) :
    ∃ σ : ∀ j, StdSimplex ℝ (RowColAct j), IsMixedNash (thresholdGame c).payoff σ :=
  exists_isMixedNash _

/-- Brouwer's theorem on the compact convex interval `[0,1]`: `x ↦ 1 - x` has a fixed point. -/
theorem interval_exists_fixedPoint : ∃ x ∈ Set.Icc (0 : ℝ) 1, 1 - x = x :=
  MathlibExt.Analysis.Convex.BrouwerFixedPoint.exists_fixedPoint isCompact_Icc (convex_Icc 0 1)
    ⟨0, by norm_num⟩ (by fun_prop) (fun x hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩)

/-- Matching pennies has no pure Nash equilibrium, in `StrategicGame.IsNash` form. -/
theorem matchingPennies_not_isNash (σ : Fin 2 → Bool) : ¬ matchingPennies.IsNash σ := by
  rw [isNash_iff_isPureNash_cost]
  exact matchingPennies_no_pure_nash_unique_mixed_nash.2.1 σ

/-- Matching pennies has exactly one mixed Nash equilibrium. -/
theorem matchingPennies_unique_isMixedNash :
    ∃! σ : Fin 2 → StdSimplex ℝ Bool, IsMixedNash matchingPennies.payoff σ :=
  matchingPennies_no_pure_nash_unique_mixed_nash.2.2.1

/-- The unique equilibrium of matching pennies plays each side with probability `1/2`. -/
theorem matchingPennies_isMixedNash_half (σ : Fin 2 → StdSimplex ℝ Bool)
    (h : IsMixedNash matchingPennies.payoff σ) (i : Fin 2) : (σ i).weights true = 1 / 2 :=
  (matchingPennies_no_pure_nash_unique_mixed_nash.2.2.2 σ).1 h i true

/-- In a game whose payoffs do not depend on the profile, the expected payoff is the constant. -/
theorem expectedPayoff_const {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] (v : ι → ℝ) (σ : ∀ i, StdSimplex ℝ (A i)) (i : ι) :
    expectedPayoff (fun j _ => v j) σ i = v i := by
  have h := (isDistribution_productDist (fun j a => (σ j).weights_nonneg a)
    (fun j => (σ j).total_of_fintype)).2
  unfold expectedPayoff
  rw [← Finset.sum_mul]
  change (∑ s, productDist (fun j => (σ j).weights) s) * v i = v i
  rw [h, one_mul]

/-- **Constant payoffs.** Every mixed profile is a mixed Nash equilibrium. -/
theorem const_isMixedNash {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] (v : ι → ℝ) (σ : ∀ i, StdSimplex ℝ (A i)) :
    IsMixedNash (fun j _ => v j) σ := fun i τ => by
  rw [expectedPayoff_const, expectedPayoff_const]

/-- Negative client: existence is not uniqueness. The constant-zero two-by-two game has two
different mixed Nash equilibria. -/
theorem const_not_unique_isMixedNash :
    ¬ ∃! σ : Fin 2 → StdSimplex ℝ (Fin 2),
      IsMixedNash (fun (_ : Fin 2) (_ : Fin 2 → Fin 2) => (0 : ℝ)) σ := by
  rintro ⟨σ, -, huniq⟩
  have h0 := huniq (fun _ => StdSimplex.single 0) (const_isMixedNash (fun _ => 0) _)
  have h1 := huniq (fun _ => StdSimplex.single 1) (const_isMixedNash (fun _ => 0) _)
  have := congrArg (fun τ : Fin 2 → StdSimplex ℝ (Fin 2) => (τ 0).weights 0) (h0.trans h1.symm)
  simp [StdSimplex.weights_single] at this

/-- In two-by-two bimatrix form, constant payoff matrices make every mixed pair an
equilibrium. -/
theorem const_isBimatrixNash (x y : StdSimplex ℝ (Fin 2)) :
    LemkeHowsonWanted.IsBimatrixNash (fun _ _ => (2 : ℝ)) (fun _ _ => -1) x y :=
  TwoByTwo.isBimatrixNash_const x y 2 (-1)

/-- With no actions there is no unit-mass vector. -/
theorem stdSimplex_empty_isEmpty : IsEmpty (StdSimplex ℝ Empty) := by
  refine ⟨fun τ => ?_⟩
  have h := τ.total_of_fintype
  simp at h

/-- If some player has no action, there is no mixed profile, and hence no mixed Nash
equilibrium. -/
theorem no_mixedProfile_of_isEmpty {ι : Type*} {A : ι → Type*} [∀ i, Fintype (A i)] (i : ι)
    [IsEmpty (A i)] (σ : ∀ j, StdSimplex ℝ (A j)) : False := by
  have h := (σ i).total_of_fintype
  simp at h

end MathlibExtTest.GameTheory.StrategicFormExercises
