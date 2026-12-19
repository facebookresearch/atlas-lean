/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Logics.StrategyLogicImperfectInformation

/-!
# Tests for strategy logic with imperfect information

A one-agent model in which the agent's Boolean action is the next position, the flag holds exactly
at `true`, and the observation is the identity relation.

* The flag holds at a position exactly when the position is `true`.
* On the quantifier-free formula `flag`, satisfaction agrees with strategy logic.
* The sentence "some strategy, uniform for the observation and bound to the agent, makes the flag
  true at the next position" passes model checking, witnessed by the strategy that always plays
  `true`. Its free names after lifting are only the extra agent, which model checking assigns.
-/

namespace Cslib.Logic.StrategyLogicImperfectInformationTests

open StrategyLogicImperfectInformationWanted

private def model : Model Unit Unit Unit Bool Bool where
  finiteAtoms := inferInstance
  finiteAgents := inferInstance
  finiteObservations := inferInstance
  finiteActions := inferInstance
  finiteStates := inferInstance
  nonemptyActions := inferInstance
  initial := false
  labels b := if b then Set.univ else ∅
  step _ moves := moves ()
  observations _ := ⊥

private abbrev S := strategy_logic_with_imperfect_information Unit Unit Unit Unit Bool Bool model

private abbrev F := Formula Unit Unit Unit Unit

-- The flag holds at a position exactly when the position is `true`.
private theorem eval_atom {s t : Bool} (ρ : model.game.Track s t)
    (χ : StrategyLogic.Assignment model.game t Unit) : S.eval ρ χ (.atom ()) ↔ t = true := by
  rw [S.atom_iff]
  cases t <;> simp [model]

-- On the quantifier-free formula `flag`, satisfaction agrees with strategy logic.
example {s t : Bool} (ρ : model.game.Track s t) (χ : StrategyLogic.Assignment model.game t Unit) :
    χ.Covers (Formula.atom () : F).lifted.free ∧ S.eval ρ χ (.atom ()) ↔
      (Formula.atom () : F).lifted.Satisfies χ :=
  S.agrees_with_strategy_logic ρ χ (.atom ()) trivial

-- Some strategy, uniform for the observation and bound to the agent, makes the flag true at the
-- next position.
private def Φ : F := .someStrategy () () (.bind () () (.next (.atom ())))

private theorem isSentence_Φ : Φ.forget.IsSentence := by
  ext k
  rcases k with ⟨⟩ | ⟨⟩
  · simp [Φ, Formula.forget, Formula.toSL, StrategyLogic.Formula.free]
  · simp [Φ, Formula.forget, Formula.toSL, StrategyLogic.Formula.free]

-- The strategy that always plays `true`.
private def alwaysTrue : GlobalStrategy model := fun _ _ => true

private theorem uniform_alwaysTrue : Uniform model () alwaysTrue := fun _ _ _ _ _ _ _ => rfl

example : S.modelCheck ⟨Φ, isSentence_Φ⟩ := by
  rw [S.modelCheck_iff]
  constructor
  · rintro ((_ | ⟨⟨⟩⟩) | ⟨⟨⟩⟩) hk
    · exact ⟨_, StrategyLogic.Assignment.set_self _ _ _⟩
    · simp [Φ, Formula.lifted, Formula.toSL, StrategyLogic.Formula.free] at hk
    · simp [Φ, Formula.lifted, Formula.toSL, StrategyLogic.Formula.free] at hk
  · change S.eval _ _ (.someStrategy () () (.bind () () (.next (.atom ()))))
    rw [S.someStrategy_iff]
    refine ⟨alwaysTrue, uniform_alwaysTrue, ?_⟩
    rw [S.bind_iff,
      ite_eq_left (by simp [Formula.forget, Formula.toSL, StrategyLogic.Formula.free])]
    refine ⟨_, StrategyLogic.Assignment.set_self _ _ _, ?_⟩
    rw [S.next_iff]
    refine ⟨fun a => a.elim (fun _ => Classical.choice model.nonemptyActions)
      (fun _ => (alwaysTrue false).shift .singleton), ?_, ?_⟩
    · rintro (_ | ⟨⟨⟩⟩)
      · simp [StrategyLogic.Assignment.set, normalize]
      · exact StrategyLogic.Assignment.set_self _ _ _
    · exact (eval_atom _ _).mpr rfl

end Cslib.Logic.StrategyLogicImperfectInformationTests
