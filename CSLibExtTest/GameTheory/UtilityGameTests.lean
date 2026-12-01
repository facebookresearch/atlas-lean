/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.GameTheory.UtilityGame
import Mathlib.Tactic.NormNum

/-!
# Utility game regressions

Overlapping action sets exercise the difference between removing a player's choice and erasing
an element from the set of selections. The constant-value games separate the validity clauses
from equality of payoffs and marginal contributions.
-/

open Finset Cslib.GameTheory

namespace UtilityGameTests

/-- Two players may each choose either element, and share the same payoff `u` and value rule. -/
private def constantPayoffGame (u : ℝ) (v : Finset Bool → ℝ) : UtilityGame Bool Bool where
  actions := fun _ => univ
  toStrategicGame := {
    payoff := fun _ _ => u
    strategy_nonempty := fun _ => ⟨⟨false, mem_univ _⟩⟩ }
  socialValue := v

private theorem boolUniv : (univ : Finset Bool) = {false, true} := by
  ext b
  cases b <;> simp

private noncomputable def countGame : UtilityGame Bool Bool :=
  constantPayoffGame 0 fun S => S.card

private def profile (a b : Bool) : countGame.Profile :=
  fun i => ⟨if i then b else a, mem_univ _⟩

private theorem chosen_shared : countGame.chosen (profile false false) = {false} := by
  ext x
  cases x <;> simp [UtilityGame.chosen, profile]

private theorem without_shared : countGame.chosenWithout (profile false false) false = {false} :=
  by
    ext x
    cases x <;> simp [UtilityGame.chosenWithout, profile]

example : countGame.marginalValue (profile false false) false = 0 := by
  simp [UtilityGame.marginalValue, UtilityGame.profileValue, chosen_shared, without_shared]

example : countGame.marginalValue (profile false true) false = 1 := by
  have hc : countGame.chosen (profile false true) = ({false, true} : Finset Bool) := by
    ext x
    cases x <;> simp [UtilityGame.chosen, profile]
  have hw : countGame.chosenWithout (profile false true) false = {true} := by
    ext x
    cases x <;> simp [UtilityGame.chosenWithout, profile]
  norm_num [UtilityGame.marginalValue, UtilityGame.profileValue, hc, hw, countGame,
    constantPayoffGame]

private noncomputable def fixed (u : ℝ) : UtilityGame Bool Bool :=
  constantPayoffGame u (fun _ => 2)

private def fixedProfile (u : ℝ) : (fixed u).Profile := fun _ => ⟨false, mem_univ _⟩

example : (fixed 1).IsValid := by
  constructor
  · intro S T x _ _
    exact le_rfl
  · intro s
    change (∑ _i : Bool, (1 : ℝ)) ≤ 2
    norm_num [boolUniv]
  · intro s i
    change (2 : ℝ) - 2 ≤ 1
    norm_num

example : ¬(fixed 1).IsBasic := by
  intro h
  have hp := h.payoff_eq_marginal (fixedProfile 1) false
  change (1 : ℝ) = 2 - 2 at hp
  norm_num at hp

example : ¬(fixed 2).IsValid := by
  intro h
  have hp := h.sum_payoff_le (fixedProfile 2)
  change (∑ _i : Bool, (2 : ℝ)) ≤ 2 at hp
  norm_num [boolUniv] at hp

example : ¬(fixed (-1)).IsValid := by
  intro h
  have hp := h.marginal_le_payoff (fixedProfile (-1)) false
  change (2 : ℝ) - 2 ≤ -1 at hp
  norm_num at hp

private noncomputable def complementarity : UtilityGame Bool Bool :=
  constantPayoffGame 1 fun S => if S.card = 2 then 3 else 2

example : ¬complementarity.IsValid := by
  intro h
  have hs := h.submodular ∅ {false} true (empty_subset _) (by simp)
  norm_num [complementarity, constantPayoffGame] at hs

example : (fixed 0).IsBasic := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro S T x _ _
    exact le_rfl
  · intro s
    change (∑ _i : Bool, (0 : ℝ)) ≤ 2
    norm_num
  · intro s i
    change (2 : ℝ) - 2 ≤ 0
    norm_num
  · intro s i
    change (0 : ℝ) = 2 - 2
    norm_num

example : (fixed 1).IsMonotone := fun _ _ _ => le_rfl

end UtilityGameTests
