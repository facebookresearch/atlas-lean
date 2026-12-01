/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.ModelTheory.UnaryNegationFragment

open FirstOrder UnaryNegation

namespace UnaryNegationFragmentTest

private inductive Rel : ℕ → Type
  | seed : Rel 1
  | edge : Rel 2

private def L : Language.{0, 0} := ⟨fun _ ↦ Empty, Rel⟩

private instance : L.Structure Bool where
  funMap f _ := Empty.elim f
  RelMap
    | Rel.seed, s => s 0 = false
    | Rel.edge, s => s 0 = false ∧ s 1 = true

private def oneVariable : Formula L 0 2 := .neg (.equal 0 0)
private def binaryNegation {p : ℕ} : Formula L p 2 := .neg (.equal 0 1)

example : oneVariable.WellFormed false := by
  simp [oneVariable, Formula.WellFormed, Formula.freeVars]

private theorem binaryNegation_not_wellFormed {p : ℕ} (fixpoints : Bool) :
    ¬ (binaryNegation (p := p)).WellFormed fixpoints := by
  intro h
  have h0 : (0 : Fin 2) ∈ ({0, 1} : Set (Fin 2)) := Or.inl rfl
  have h1 : (1 : Fin 2) ∈ ({0, 1} : Set (Fin 2)) := Or.inr rfl
  exact (by decide : (0 : Fin 2) ≠ 1) (h.1 h0 h1)

-- An outer connective or binder must not legitimize an ill-formed subformula.
example : ¬ (.conj binaryNegation (.equal 0 0) : Formula L 0 2).WellFormed false :=
  fun h ↦ binaryNegation_not_wellFormed false h.1

example : ¬ (.conj (.equal 0 0) binaryNegation : Formula L 0 2).WellFormed false :=
  fun h ↦ binaryNegation_not_wellFormed false h.2

example : ¬ (.disj binaryNegation (.equal 0 0) : Formula L 0 2).WellFormed false :=
  fun h ↦ binaryNegation_not_wellFormed false h.1

example : ¬ (.disj (.equal 0 0) binaryNegation : Formula L 0 2).WellFormed false :=
  fun h ↦ binaryNegation_not_wellFormed false h.2

example : ¬ (.ex binaryNegation : Formula L 0 1).WellFormed false :=
  binaryNegation_not_wellFormed false

example : (.neg (.ex (.equal 0 1)) : Formula L 0 1).WellFormed false :=
  ⟨fun _ _ _ _ ↦ Subsingleton.elim _ _, trivial⟩

example : ¬ (.neg (.ex binaryNegation) : Formula L 0 1).WellFormed false :=
  fun h ↦ binaryNegation_not_wellFormed false h.2

example : ¬ (.lfp (.ex binaryNegation) 0 : Formula L 0 1).WellFormed true :=
  fun h ↦ binaryNegation_not_wellFormed true h.2.1

example : ¬ (.pred 0 0 : Formula L 1 1).WellFormed false := Bool.noConfusion

example : (.pred 0 0 : Formula L 1 1).WellFormed true := rfl

-- Equality compares the denoted elements, even when the variable names are distinct.
example : (.equal 0 1 : Formula L 0 2).Realize Fin.elim0 ![true, true] := rfl

example : ¬ (.equal 0 1 : Formula L 0 2).Realize Fin.elim0 ![false, true] := Bool.noConfusion

-- The same negated relation is true at the nonseed and false at the seed.
private def nonseed : Formula L 0 1 := .neg (.rel Rel.seed ![0])

example : nonseed.Realize Fin.elim0 (fun _ ↦ true) := Bool.noConfusion

example : ¬ nonseed.Realize Fin.elim0 (fun _ ↦ false) := fun h ↦ h rfl

-- Quantification hides the last element slot, not the earlier slot.
example : (.ex (.equal 0 1) : Formula L 0 1).freeVars = {0} := by
  ext i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  simp [Formula.freeVars]

private def reachBody : Formula L 1 1 :=
  .disj (.rel Rel.seed ![0]) (.ex (.conj (.rel Rel.edge ![1, 0]) (.pred 0 1)))

private def reachable : Formula L 0 1 := .lfp reachBody 0

example : reachable.WellFormed true := by
  simp [reachable, reachBody, Formula.WellFormed, Formula.HasPolarity]

example : ¬ reachable.WellFormed false := by
  simp [reachable, Formula.WellFormed]

example : ¬ (.lfp (.neg (.pred 0 0)) 0 : Formula L 0 1).WellFormed true := by
  simp [Formula.WellFormed, Formula.HasPolarity]

-- The least fixed point includes the nonseed node because it has a predecessor in the seed.
private theorem reachable_true : reachable.Realize Fin.elim0 (fun _ ↦ true) := by
  intro S hS
  have hs : false ∈ S := hS false (Or.inl rfl)
  exact hS true (Or.inr ⟨false, ⟨⟨rfl, rfl⟩, hs⟩⟩)

private theorem reachBody_positive : reachBody.HasPolarity (Fin.last 0) true := by
  simp [reachBody, Formula.HasPolarity]

example : true ∈ (reachBody.fixedPointOperator (M := Bool) Fin.elim0 reachBody_positive).lfp :=
  (reachBody.realize_lfp_iff Fin.elim0 (fun _ ↦ true) 0 reachBody_positive).mp reachable_true

-- The identity operator has many fixed sets, but its least one is empty.
example : ¬ (.lfp (.pred 0 0) 0 : Formula L 0 1).Realize Fin.elim0 (fun _ ↦ true) := by
  intro h
  exact h ∅ (fun _ ha ↦ by simpa only [Formula.Realize, Fin.snoc_zero] using ha)

-- The inner binder must leave an occurrence of the earlier predicate visible to the outer check.
private def nestedNegative : Formula L 1 1 := .lfp (.neg (.pred 0 0)) 0

example : nestedNegative.WellFormed true := by
  simp [nestedNegative, Formula.WellFormed, Formula.HasPolarity, Formula.freeVars]

example : ¬ (.lfp nestedNegative 0 : Formula L 0 1).WellFormed true := by
  simp [nestedNegative, Formula.WellFormed, Formula.HasPolarity, Formula.freeVars]

end UnaryNegationFragmentTest
