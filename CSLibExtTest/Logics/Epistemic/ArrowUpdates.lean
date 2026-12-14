/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Epistemic.ArrowUpdates

open Cslib.Epistemic Cslib.Epistemic.ArrowUpdates

namespace ArrowUpdatesTest

private def model : Model Bool Bool Bool :=
  ⟨fun _ s t ↦ s ≠ t, fun w a ↦ w = a, ⟨false⟩⟩

private abbrev BaseUpdate := Update Bool Bool false false

private def forward : BaseUpdate := .clause (.atom false) false (.atom true)

private def backward : BaseUpdate := .clause (.atom true) false (.atom false)

example : (applyUpdate forward model).rel false false true :=
  ⟨Bool.noConfusion, rfl, rfl, rfl⟩

-- The opposite arrow exists, but both endpoint guards would be wrong.
example : ¬ (applyUpdate forward model).rel false true false :=
  fun h ↦ Bool.noConfusion h.2.2.1

example : ¬ (applyUpdate forward model).rel true false true :=
  fun h ↦ Bool.noConfusion h.2.1

-- Any matching clause suffices, but no clause can introduce a new arrow.
example : (applyUpdate (.combine forward backward) model).rel false true false :=
  ⟨Bool.noConfusion, Or.inr ⟨rfl, rfl, rfl⟩⟩

private def loopClause : BaseUpdate := .clause (.atom false) false (.atom false)

example : ¬ (applyUpdate loopClause model).rel false false false := fun h ↦ h.1 rfl

-- Each guard matters separately, even when the original arrow and other guard are present.
example : ¬ (applyUpdate loopClause model).rel false false true :=
  fun h ↦ Bool.noConfusion h.2.2.2

private def wrongSource : BaseUpdate := .clause (.atom true) false (.atom true)

example : ¬ (applyUpdate wrongSource model).rel false false true :=
  fun h ↦ Bool.noConfusion h.2.2.1

-- The old arrow for the other agent falsifies the source guard, even though it would be erased.
private def guardedByBox : BaseUpdate := .clause (.box true .bot) false (.atom true)

example : ¬ (applyUpdate guardedByBox model).rel false false true :=
  fun h ↦ h.2.2.1 true Bool.noConfusion

-- An explicit update can remove every outgoing arrow of one agent without touching valuation.
example : (Formula.after forward (.box true .bot)).Realize model false := by
  intro _ h
  exact Bool.noConfusion h.2.1

example : (Formula.after forward (.atom false)).Realize model false := rfl

private def erase : BaseUpdate := .clause .bot false .bot

-- The same explicit update appears in the arbitrary quantifier, also with common knowledge.
example (U : Update Bool Bool true false) :
    applyBaseUpdate U model = applyUpdate U model :=
  applyBaseUpdate_eq_applyUpdate U model

example : (Formula.allUpdates rfl (.atom false) : AAUL Bool Bool).Realize model false := by
  apply (realize_allUpdates_applyUpdate (.atom false) model false).mpr
  intro U
  rfl

-- The arbitrary quantifier includes the explicit update that erases all outgoing arrows.
example : ¬ (Formula.allUpdates rfl (.neg (.box false .bot)) : AAUL Bool Bool).Realize
    model false := by
  intro h
  have hn := (realize_allUpdates_applyUpdate (.neg (.box false .bot)) model false).mp h erase
  exact hn (fun _ hr ↦ hr.2.2.1)

private def dead : Model Bool Bool Bool := {model with rel := fun _ _ _ ↦ False}

-- Common knowledge on a dead-end frame still evaluates the starting world.
example : ¬ (Formula.commonKnowledge rfl (.atom true) : AULC Bool Bool).Realize dead false := by
  intro h
  exact Bool.noConfusion (h false Relation.ReflTransGen.refl)

-- Common knowledge checks nontrivial paths as well as the starting world.
example : ¬ (Formula.commonKnowledge rfl (.atom false) : AULC Bool Bool).Realize model false := by
  intro h
  have hr : groupRel model Set.univ false true := ⟨false, trivial, Bool.noConfusion⟩
  exact Bool.noConfusion (h true (Relation.ReflTransGen.single hr))

example : Satisfiable (.atom false : AUL Bool Bool) := ⟨Bool, model, false, rfl⟩

example : ¬ Valid (.bot : AUL Bool Bool) := fun h ↦ h Bool model false

end ArrowUpdatesTest
