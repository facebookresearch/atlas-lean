/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Modal.Quantified

/-! Regression tests for the scoped syntax and the expanding-domain semantics. -/

namespace Cslib.Modal.Quantified

private def growing : PredicateFrame Bool Bool where
  nonempty_world := ⟨false⟩
  rel w z := w = false ∧ z = true
  domain w := {a | a = false ∨ w = true}
  nonempty_domain _ := ⟨false, Or.inl rfl⟩
  expanding := by
    intro _ _ h _ _
    exact Or.inr h.2

private def model : PredicateModel Bool Bool where
  frame := growing
  interp _ _ _ g := ∀ i, (g i).val = false

private def allFalse : Formula 0 :=
  .all (.atom (arity := 1) 0 (fun _ => 0))

-- The local universal quantifier sees only the current world's individuals.
example : model.Satisfies false allFalse Fin.elim0 := by
  change ∀ a : growing.At false, ∀ _ : Fin 1, a.val = false
  intro a _
  exact a.property.resolve_right Bool.false_ne_true

-- Boxing the same formula fails: its successor domain contains a new individual.
example : ¬ model.Satisfies false (.box allFalse) Fin.elim0 := by
  intro h
  have step := h true ⟨rfl, rfl⟩
  have bad := step (⟨true, Or.inr rfl⟩ : growing.At true) (0 : Fin 1)
  exact Bool.false_ne_true bad.symm

private def unrelated : PredicateFrame Bool Bool where
  nonempty_world := ⟨false⟩
  rel _ _ := False
  domain w := {a | a = w}
  nonempty_domain w := ⟨w, rfl⟩
  expanding := by intro _ _ h; contradiction

-- Constant domains must agree along edges, not at unrelated worlds.
example : unrelated.ConstantDomains := by
  intro _ _ h
  contradiction

example : unrelated.domain false ≠ unrelated.domain true := by
  intro h
  have hf : false ∈ unrelated.domain false := rfl
  rw [h] at hf
  exact Bool.false_ne_true hf

private def mentionsAmbient : Formula.PredicateSubstitution 1 := fun k p =>
  .atom (arity := 1) p (fun _ => Fin.natAdd k 0)

-- The replacement's ambient variable is shifted, not captured by the binder.
example : (Formula.all (n := 1) (.atom (arity := 1) 0 (fun _ => 0))).substPred
    mentionsAmbient id = .all (.atom (arity := 1) 0 (fun _ => 1)) := rfl

example (L : Set (Cslib.Modal.Formula ℕ)) (p : Cslib.Modal.Formula ℕ) (hp : p ∈ L) :
    Derivable.{0} L (Formula.box (Formula.ofModal (n := 0) p)) :=
  .nec (.modalAxiom hp)

end Cslib.Modal.Quantified
