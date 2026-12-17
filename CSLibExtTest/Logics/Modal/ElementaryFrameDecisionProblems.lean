/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Modal.ElementaryFrameDecisionProblems

/-!
# Tests for elementary-frame modal decision problems

The tests exercise named-variable closure, rebinding and semantics, universal Horn semantics with
positive and false conclusions, and all three predicates on the repository's canonical encoding
of one atomic modal formula.
-/

open FirstOrder FirstOrder.Language
open MetaMathlibExt.Complexity.NPComplete.ModalLogicS5Satisfiability
  (WellFormed parse)

namespace Cslib.Modal.ElementaryFrames.Test

private def closedEqualityFO2 : TwoVariableFormula :=
  .all 0 (.equal 0 0)

example : closedEqualityFO2.IsSentence := by
  rfl

example {W : Type} (rel : W → W → Prop) (v : Fin 2 → W) :
    closedEqualityFO2.Realize rel v := by
  intro w
  rfl

example : IsTwoVariable (⊤ : frameLanguage.Sentence) := by
  refine ⟨closedEqualityFO2, by rfl, ?_⟩
  intro W rel hW v
  simp [closedEqualityFO2, TwoVariableFormula.Realize]

private def symmetryFO2 : TwoVariableFormula :=
  .all 0 (.all 1 (.implication (.related 0 1) (.related 1 0)))

example (v : Fin 2 → Bool) : symmetryFO2.Realize (· = ·) v := by
  simp [symmetryFO2, TwoVariableFormula.Realize, eq_comm]

example (v : Fin 2 → Bool) :
    ¬symmetryFO2.Realize (fun x y ↦ x = false ∧ y = true) v := by
  simp [symmetryFO2, TwoVariableFormula.Realize]

private def hasSuccessorFO2 : TwoVariableFormula :=
  .all 0 (.ex 1 (.related 0 1))

example (v : Fin 2 → Bool) : hasSuccessorFO2.Realize (fun _ _ ↦ True) v := by
  simp [hasSuccessorFO2, TwoVariableFormula.Realize]

private def validEqualityHorn : UniversalHornClause where
  premises := []
  conclusion := some (.equal 0 0)

example {W : Type} (rel : W → W → Prop) : validEqualityHorn.Realize rel := by
  intro v _
  rfl

private def irreflexiveHorn : UniversalHornClause where
  premises := [.related 0 0]
  conclusion := none

example : irreflexiveHorn.Realize (fun _ _ : Bool ↦ False) := by
  simp [irreflexiveHorn, UniversalHornClause.Realize, FrameAtom.Realize]

example : ¬irreflexiveHorn.Realize (fun _ _ : Unit ↦ True) := by
  simp [irreflexiveHorn, UniversalHornClause.Realize, FrameAtom.Realize]

example : IsUniversalHorn (⊤ : frameLanguage.Sentence) := by
  refine ⟨[], ?_⟩
  simp

private def atomInstance : SatisfiabilityInstance := (1, [3])

private def oneWorld : KripkeModel Unit ℕ :=
  ⟨⟨()⟩, fun _ _ ↦ False, fun _ _ ↦ True⟩

private theorem atomInstance_wellFormed : WellFormed atomInstance := by
  simp [atomInstance, WellFormed, parse]

private theorem oneWorld_models_top : FrameModels oneWorld (⊤ : frameLanguage.Sentence) := by
  simp [FrameModels]

example : GlobalSatisfiabilityProblem (⊤ : frameLanguage.Sentence) atomInstance := by
  refine ⟨atomInstance_wellFormed, .atom 0, rfl, Unit, oneWorld, oneWorld_models_top, ?_⟩
  intro w
  simp [oneWorld]

example : FiniteGlobalSatisfiabilityProblem (⊤ : frameLanguage.Sentence) atomInstance := by
  refine ⟨atomInstance_wellFormed, .atom 0, rfl, Unit, oneWorld, inferInstance,
    oneWorld_models_top, ?_⟩
  intro w
  simp [oneWorld]

example : LocalSatisfiabilityProblem (⊤ : frameLanguage.Sentence) atomInstance := by
  refine ⟨atomInstance_wellFormed, .atom 0, rfl, Unit, oneWorld, (), oneWorld_models_top, ?_⟩
  simp [oneWorld]

end Cslib.Modal.ElementaryFrames.Test
