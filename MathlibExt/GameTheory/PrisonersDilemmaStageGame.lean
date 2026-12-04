/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.RepeatedPrisonersDilemma
public import MathlibExt.GameTheory.StrategicGame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The prisoner's dilemma as a strategic game

The stage payoffs `RepeatedPrisonersDilemma.Payoffs.stage` define a two-player strategic game
(`Payoffs.stageGame`): the players are `Bool`, the opponent of player `i` is `!i`, an action is
`true` (cooperate) or `false` (defect), and player `i`'s payoff is `g.stage (a i) (a (!i))`. The
concrete payoffs `(T, R, P, S) = (5, 3, 1, 0)` are `Payoffs.classic`.

## Main results

* `RepeatedPrisonersDilemma.Payoffs.stageGame_isNash_iff`: if defecting pays strictly more
  against either action of the opponent (`R < T` and `S < P`), mutual defection is the unique pure
  Nash equilibrium of the stage game.
* `RepeatedPrisonersDilemma.Payoffs.classic_reward_lt_temptation` and
  `RepeatedPrisonersDilemma.Payoffs.classic_sucker_lt_punishment`: `Payoffs.classic` satisfies
  both hypotheses.

## References

* M. J. Osborne and A. Rubinstein, *A Course in Game Theory*, MIT Press, 1994, Section 2.3
  (the prisoner's dilemma) and Definition 14.1 (Nash equilibrium).
-/

@[expose] public section

namespace MathlibExt.GameTheory.RepeatedPrisonersDilemma

/-- The prisoner's dilemma as a two-player strategic game: the players are `Bool`, the opponent of
player `i` is `!i`, an action is `true` (cooperate) or `false` (defect), and player `i`'s payoff is
`g.stage (a i) (a (!i))`. -/
def Payoffs.stageGame (g : Payoffs) : StrategicGame Bool (fun _ => Bool) where
  payoff i a := g.stage (a i) (a (!i))
  strategy_nonempty _ := ⟨true⟩

/-- The prisoner's dilemma `(T, R, P, S) = (5, 3, 1, 0)`. -/
def Payoffs.classic : Payoffs :=
  ⟨5, 3, 1, 0⟩

namespace Payoffs

private theorem not_ne (i : Bool) : (!i) ≠ i := by
  cases i <;> decide

/-- If defecting pays strictly more against either action of the opponent (`R < T` and `S < P`),
mutual defection is the unique pure Nash equilibrium of the stage game. -/
theorem stageGame_isNash_iff (g : Payoffs) (hRT : g.reward < g.temptation)
    (hSP : g.sucker < g.punishment) (a : Bool → Bool) :
    g.stageGame.IsNash a ↔ a = fun _ => false := by
  rw [StrategicGame.isNash_iff_update_le]
  constructor
  · intro h
    funext i
    have key := h i false
    cases hi : a i
    · rfl
    · exfalso
      simp only [stageGame, Function.update_self, Function.update_of_ne (not_ne i), hi] at key
      cases hj : a (!i) <;> simp only [hj, stage] at key <;> linarith
  · rintro rfl i t
    simp only [stageGame, Function.update_self, Function.update_of_ne (not_ne i)]
    cases t
    · exact le_rfl
    · simp only [stage]
      exact hSP.le

/-- In `(5, 3, 1, 0)`, defecting against a cooperator pays more than cooperating. -/
theorem classic_reward_lt_temptation : classic.reward < classic.temptation := by
  norm_num [classic]

/-- In `(5, 3, 1, 0)`, defecting against a defector pays more than cooperating. -/
theorem classic_sucker_lt_punishment : classic.sucker < classic.punishment := by
  norm_num [classic]

end Payoffs

end MathlibExt.GameTheory.RepeatedPrisonersDilemma
