/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.SeparationLogic.InductiveEntailment

/-!
# Tests for separation-logic inductive entailment
-/

namespace Cslib.SeparationLogic.InductiveEntailment

private def unary : PredicateSymbol := ⟨0, 1⟩

private def cellRule : Rule where
  symbol := unary
  parameters := [0]
  body := [.pointsTo 0 [none]]

private def cellSID : SID := ⟨[cellRule]⟩

private def cellFormula : Formula := .atom (.pred unary [0])

private def cellStore : Store Nat := fun x => if x = 0 then some 1 else none

private def cellHeap : Heap Nat := fun location => if location = 1 then some [0] else none

private def emptyHeap : Heap Nat := fun _ => none

private theorem cellRule_progressing : cellRule.Progressing 1 := by
  refine ⟨[none], 0, [], [], [], rfl, rfl, rfl, ?_⟩
  simp

private theorem cellRule_connected : cellRule.Connected 1 := by
  refine ⟨[none], ?_, ?_⟩
  · refine ⟨0, [], [], [], rfl, rfl, rfl, ?_⟩
    simp
  · intro symbol arguments occurrence
    simp [cellRule] at occurrence

private theorem cellStore_valid : Store.Valid 0 cellStore := by
  simp [Store.Valid, cellStore]

private theorem pointsTo_holds :
    SatisfiesAtom cellSID 1 0 cellStore cellHeap (.pointsTo 0 [none]) := by
  refine @SatisfiesAtom.pointsTo cellSID 1 Nat 0 cellStore cellHeap 0 [none] 1 [0]
    rfl ?_ ?_ ?_ ?_
  · simp [cellStore]
  · simp [Term.evaluate]
  · simp [cellHeap]
  · intro other hne
    simp [cellHeap, hne]

private theorem body_holds :
    SatisfiesAtoms cellSID 1 0 cellStore cellHeap cellRule.body := by
  refine SatisfiesAtoms.cons (headHeap := cellHeap) (tailHeap := emptyHeap) ?_ ?_
    pointsTo_holds ?_
  · intro location
    exact Or.inr rfl
  · funext location
    unfold Heap.union
    cases h : cellHeap location <;> simp [emptyHeap]
  · exact SatisfiesAtoms.nil (by intro location; rfl)

private theorem predicate_holds :
    SatisfiesAtom cellSID 1 0 cellStore cellHeap (.pred unary [0]) := by
  refine SatisfiesAtom.predicate (rule := cellRule) (bodyStore := cellStore)
    (by simp [cellSID]) rfl rfl ?_ cellStore_valid ?_ ?_
  · intro x hx
    simp at hx
    subst x
    exact ⟨1, by simp [cellStore]⟩
  · simp [cellRule]
  · simpa [cellRule] using body_holds

example : cellRule.WellFormed 1 := by
  simp [Rule.WellFormed, Atom.WellFormed, cellRule, unary]

example : SatisfiesAtom cellSID 1 0 cellStore cellHeap (.pointsTo 0 [none]) :=
  pointsTo_holds

example : SatisfiesAtom cellSID 1 0 cellStore cellHeap (.pred unary [0]) :=
  predicate_holds

example : Satisfies cellSID 1 0 cellStore cellHeap cellFormula :=
  Satisfies.atom predicate_holds

private def cellProblem : EntailmentProblem where
  recordSize := 1
  left := cellFormula
  right := cellFormula
  sid := cellSID
  leftQuantifierFree := by simp [cellFormula, Formula.QuantifierFree]
  syntaxWellFormed := by
    simp [cellFormula, cellSID, cellRule, unary, Formula.WellFormed, Atom.WellFormed,
      SID.WellFormed, Rule.WellFormed]

private theorem cellSID_progressing : cellSID.ProgressingFor 1 cellFormula := by
  intro rule member _
  simp [cellSID] at member
  subst rule
  exact cellRule_progressing

private theorem cellSID_connected : cellSID.ConnectedFor 1 cellFormula := by
  intro rule member _
  simp [cellSID] at member
  subst rule
  exact cellRule_connected

private theorem cellRule_established : cellSID.Established cellRule := by
  simp [SID.Established, Rule.existentialVariables, Atom.vars, Term.vars, cellRule]

private theorem cellSID_established : cellSID.EstablishedFor cellFormula := by
  intro rule member _
  simp [cellSID] at member
  subst rule
  exact cellRule_established

example : cellProblem.IsProgressingConnectedLeftEstablished := by
  exact ⟨⟨cellSID_progressing, cellSID_progressing⟩,
    ⟨cellSID_connected, cellSID_connected⟩, cellSID_established⟩

example : cellProblem.Valid := by
  intro Location _ _ bottom store heap _ _ holds
  exact holds

private def danglingRule : Rule where
  symbol := unary
  parameters := [0]
  body := [.pointsTo 0 [some 1]]

private def danglingSID : SID := ⟨[danglingRule]⟩

private def danglingStart : SymbolicHeap where
  bound := danglingRule.existentialVariables
  atoms := danglingRule.body

private theorem reflTransGen_false_iff {α : Type*} {x y : α} :
    Relation.ReflTransGen (fun _ _ : α => False) x y ↔ x = y := by
  constructor
  · intro relation
    induction relation with
    | refl => rfl
    | tail _ impossible _ => exact False.elim impossible
  · rintro rfl
    exact Relation.ReflTransGen.refl

example : ¬danglingStart.Allocates 1 := by
  simp [SymbolicHeap.Allocates, SymbolicHeap.Equated, danglingStart, danglingRule,
    reflTransGen_false_iff]

example : ¬danglingSID.Established danglingRule := by
  intro established
  have existential : 1 ∈ danglingRule.existentialVariables := by
    simp [Rule.existentialVariables, Atom.vars, Term.vars, danglingRule]
  have unfolded : danglingSID.Unfolding danglingStart danglingStart := by
    exact Relation.ReflTransGen.refl
  have predicateLess : danglingStart.PredicateLess := by
    simp [SymbolicHeap.PredicateLess, Atom.IsPredicate, danglingStart, danglingRule]
  exact (show ¬danglingStart.Allocates 1 by
    simp [SymbolicHeap.Allocates, SymbolicHeap.Equated, danglingStart, danglingRule,
      reflTransGen_false_iff])
      (established 1 existential danglingStart unfolded predicateLess)

private def nullary : PredicateSymbol := ⟨1, 0⟩

private def disconnectedRule : Rule where
  symbol := unary
  parameters := [0]
  body := [.pointsTo 0 [none], .pred nullary []]

example : ¬disconnectedRule.Connected 1 := by
  intro connected
  obtain ⟨targets, _, children⟩ := connected
  obtain ⟨first, rest, impossible, _⟩ := children nullary [] (by simp [disconnectedRule])
  cases impossible

end Cslib.SeparationLogic.InductiveEntailment
