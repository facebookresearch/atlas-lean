/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Modal.ALC

open Cslib.Logic.Modal Cslib.Logic.Modal.ALC
open scoped Cslib.Logic

namespace ALCTest

private abbrev TestInterpretation := Interpretation.{0, 0, 0, 0} Bool Unit Bool
private abbrev TestConcept := Concept Bool Unit
private abbrev TestAssertion := Assertion Bool Unit Bool

-- `false` and `true` as individual names both denote world `false`. Its sole
-- successor is unnamed and realizes exactly the concept name `true`.
private def model : TestInterpretation where
  Domain := Bool
  nonempty_domain := ⟨false⟩
  modal := ⟨⟨fun _ x ys ↦ x = false ∧ ys PUnit.unit = true⟩, fun x a ↦ x = a⟩
  individual := fun _ ↦ false

private def namedConcept : TestAssertion := .concept (.atom false) true
private def namedRole : TestAssertion := .role () false true

example : namedConcept.Holds model := rfl

example : ¬ namedRole.Holds model := by
  change ¬ (false = false ∧ false = true)
  simp

-- Changing name denotations makes the forward edge, but not its reverse, hold.
private def bothNamed : TestInterpretation := {model with individual := id}

example : namedRole.Holds bothNamed := ⟨rfl, rfl⟩

example : ¬ (Assertion.role () true false : TestAssertion).Holds bothNamed := by
  change ¬ (true = false ∧ false = true)
  simp

-- The role restriction follows the relation; it is not evaluation at the base world.
example : Satisfies model.modal false (d⟨()⟩(.atom true : TestConcept)) := by
  apply Satisfies.dynDiamond_iff_exists.mpr
  exact ⟨true, ⟨rfl, rfl⟩, rfl⟩

example : ¬ Satisfies model.modal false (d[()](.atom false : TestConcept)) := by
  intro h
  have ht := Satisfies.dynBox_iff_forall.mp h true ⟨rfl, rfl⟩
  exact Bool.noConfusion ht

-- A TBox quantifies over the unnamed world too.
private def impossibleTBox : TBox Bool Unit := [⟨.true, .atom false⟩]

example : ¬ model.ModelsTBox impossibleTBox := by
  intro h
  have ht := h ⟨.true, .atom false⟩ (by simp [impossibleTBox]) true Satisfies.true
  exact Bool.noConfusion ht

example : Consistent.{0, 0, 0, 0} [] [namedConcept] := by
  exact ⟨model, by simp [Interpretation.ModelsTBox], by
    simpa [Interpretation.ModelsABox] using (show namedConcept.Holds model from rfl)⟩

example : ¬ Consistent.{0, 0, 0, 0} ([] : TBox Bool Unit)
    ([.concept .false true] : ABox Bool Unit Bool) := by
  intro ⟨I, _, hA⟩
  exact hA (.concept .false true) (by simp)

example : Entails.{0, 0, 0, 0} [] [namedConcept] namedConcept := by
  intro I _ hA
  exact hA _ (by simp)

-- Sharing a signature and a TBox does not make arbitrary assertions entailed.
example : ¬ Entails.{0, 0, 0, 0} [] [namedConcept] namedRole := by
  intro h
  have hr := h model (by simp [Interpretation.ModelsTBox]) (by
    simpa [Interpretation.ModelsABox] using (show namedConcept.Holds model from rfl))
  change false = false ∧ false = true at hr
  exact Bool.noConfusion hr.2

-- At the successor-free world, universal and existential restriction differ.
example : Satisfies model.modal true (d[()](.false : TestConcept)) := by
  apply Satisfies.dynBox_iff_forall.mpr
  intro x hx
  exact Bool.noConfusion hx.1

example : ¬ Satisfies model.modal true (d⟨()⟩(.true : TestConcept)) := by
  intro h
  obtain ⟨_, hx, _⟩ := Satisfies.dynDiamond_iff_exists.mp h
  exact Bool.noConfusion hx.1

-- TBox-only queries reuse the same frame and valuation without supplying any names.
private def namelessModel : Interpretation.{0, 0, 0, 0} Bool Unit Empty :=
  ⟨model.Domain, model.nonempty_domain, model.modal, Empty.elim⟩

private def noTrueConcept : TBox Bool Unit := [⟨.atom true, .false⟩]

example : ConceptSatisfiable.{0, 0, 0} [] (.atom true : TestConcept) :=
  ⟨namelessModel, by simp [Interpretation.ModelsTBox], true, rfl⟩

example : ¬ ConceptSatisfiable.{0, 0, 0} noTrueConcept (.atom true) := by
  rintro ⟨I, hT, x, hx⟩
  exact hT ⟨.atom true, .false⟩ (by simp [noTrueConcept]) x hx

example : ¬ IsSubsumedBy.{0, 0, 0} [] (.atom true : TestConcept) (.atom false) := by
  intro h
  exact Bool.noConfusion (h namelessModel (by simp [Interpretation.ModelsTBox]) true rfl)

example : IsSubsumedBy.{0, 0, 0} [] (.false : TestConcept) .true := by
  intro _ _ _ h
  exact h.elim

private theorem isSubsumedByFalse :
    IsSubsumedBy.{0, 0, 0} noTrueConcept (.atom true) .false := by
  intro I hT x hx
  exact hT ⟨.atom true, .false⟩ (by simp [noTrueConcept]) x hx

example : ¬ ConceptSatisfiable.{0, 0, 0} noTrueConcept
    ((.atom true : TestConcept).and (.false : TestConcept).not) :=
  (isSubsumedBy_iff_not_satisfiable noTrueConcept _ _).mp isSubsumedByFalse

-- The inclusion `⊤ ⊑ ⊥` has no ALC model, even without individual names.
example : ¬ Consistent.{0, 0, 0, 0} ([⟨.true, .false⟩] : TBox Bool Unit)
    ([] : ABox Bool Unit PEmpty) := by
  rintro ⟨I, hT, _⟩
  obtain ⟨x⟩ := I.nonempty_domain
  exact hT ⟨.true, .false⟩ (by simp) x Satisfies.true

end ALCTest
