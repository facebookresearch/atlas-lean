/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.IndirectInvasionsRepeatedPrisonersDilemma
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for `Domains.Biology.Ecology.IndirectInvasionsRepeatedPrisonersDilemma`

* tit-for-tat, the memory-one strategy `(1, 0, 1, 0; 1)`, is pure, cooperates in every round
  against itself, and earns `R` against itself;
* always-cooperate is a neutral mutant of tit-for-tat, which is therefore not evolutionarily
  stable, for every `δ`;
* with `T, R, P, S = 5, 3, 1, 0` and `δ = 3 / 4`, the bounds of
  `indirect_invasions_repeated_prisoners_dilemma` hold: tit-for-tat is not robust against
  indirect invasions, and there are infinitely many neutrally stable strategies;
* the delayed grim strategies are pure and have the levels of cooperation `δ ^ k`; with `k = 0`
  this is grim trigger, which cooperates in every round against itself. -/

namespace DomainsTest.Biology.Ecology.IndirectInvasionsRepeatedPrisonersDilemma

open Domains.Biology.Ecology.IteratedGameMeanDistribution
open Domains.Biology.Ecology.IteratedGamePureStrategy
open Domains.Biology.Ecology.IndirectInvasionsRepeatedPrisonersDilemma
open MathlibExt.GameTheory MathlibExt.GameTheory.EvolutionaryGame

/-- Tit-for-tat, as the memory-one strategy `(1, 0, 1, 0; 1)`: cooperate in round `0`, then
cooperate exactly when the co-player cooperated in the previous round. -/
noncomputable def tft : Strategy :=
  memoryOne ![1, 0, 1, 0] 1

theorem isPure_tft : IsPure tft := by
  intro t h
  cases t with
  | zero => exact Or.inr rfl
  | succ t =>
    simp only [tft, memoryOne_coop_succ]
    generalize h (Fin.last t) = o
    fin_cases o <;> simp

/-- Tit-for-tat as a pure strategy. -/
noncomputable def tftPure : PureStrategy :=
  ⟨tft, isPure_tft⟩

/-- Always-cooperate as a pure strategy. -/
noncomputable def allCPure : PureStrategy :=
  ⟨allC, isPure_ofAction _⟩

theorem tft_coop_zeros (t : ℕ) : tft.coop t (fun _ => 0) = 1 := by
  cases t with
  | zero => rfl
  | succ t => simp [tft, memoryOne_coop_succ]

theorem play_tft_self : play tft tft = fun _ => 0 :=
  play_eq_of_forall fun t => outcome_eq_zero (tft_coop_zeros t) (by
    rw [show (Equiv.swap (1 : Fin 4) 2 ∘ fun _ : Fin t => (0 : Fin 4)) = fun _ => 0 from
      swap_comp_eq_self fun _ => Or.inl rfl]
    exact tft_coop_zeros t)

/- Tit-for-tat earns `R` against itself. -/
example {R S T P δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) : payoff R S T P δ tftPure tftPure = R := by
  rw [payoff_eq hδ₀ hδ₁]
  simp only [tftPure, play_tft_self]
  simp only [WantedExt.Biology.Ecology.ZeroDeterminantStrategyWanted.payoffX, Matrix.cons_val,
    tsum_mul_right, tsum_geometric_of_lt_one hδ₀ hδ₁]
  field_simp [show (1 - δ) ≠ 0 by linarith]

/- Always-cooperate acts as tit-for-tat after the histories of tit-for-tat against itself, so it is
a neutral mutant of tit-for-tat, for every `δ`. -/
theorem neutral_tft_allC {R S T P : ℝ} (δ : ℝ) :
    IsNeutralMutant (payoff R S T P δ) tftPure allCPure := by
  refine isNeutralMutant_of_agree (fun t => ?_) δ
  simp only [allCPure, tftPure, play_tft_self, allC_coop, tft_coop_zeros]

example {R S T P : ℝ} (δ : ℝ) : ¬ IsEvolutionarilyStable (payoff R S T P δ) tftPure :=
  not_isEvolutionarilyStable_of_isNeutralMutant (neutral_tft_allC δ) fun h => by
    have := congrArg (fun a : PureStrategy => a.1.coop 1 (fun _ => 1)) h
    simp [allCPure, tftPure, allC_coop, tft, memoryOne_coop_succ] at this

example : ¬ IsRobustAgainstIndirectInvasions (payoff 3 0 5 1 (3 / 4)) tftPure :=
  ((indirect_invasions_repeated_prisoners_dilemma (by norm_num) (by norm_num) (by norm_num)).2.2.1
    (3 / 4) (by norm_num) (by norm_num)).2 tftPure

example : {s : PureStrategy | IsNeutrallyStable (payoff 3 0 5 1 (3 / 4)) s}.Infinite :=
  ((indirect_invasions_repeated_prisoners_dilemma (by norm_num) (by norm_num) (by norm_num)).2.2.2
    (3 / 4) (by norm_num) (by norm_num)).2.1

/- Delayed grim with `k = 0` is grim trigger: it cooperates in every round against itself. -/
example : play (delayedGrim 0) (delayedGrim 0) = fun _ => 0 := by
  rw [play_delayedGrim_self]
  funext t
  simp [grimOutcome]

example : discountedDist (delayedGrim 2) (delayedGrim 2) (1 / 2) 0 = 1 / 4 := by
  rw [discountedDist_delayedGrim_zero (by norm_num) (by norm_num)]
  norm_num

example : IsNeutrallyStable (payoff 3 0 5 1 (3 / 4)) ⟨delayedGrim 3, isPure_ofAction _⟩ :=
  isNeutrallyStable_delayedGrim (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) 3

end DomainsTest.Biology.Ecology.IndirectInvasionsRepeatedPrisonersDilemma
