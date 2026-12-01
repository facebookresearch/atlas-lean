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

-- The propositional K axiom enters the quantified system without any extra axiom.
example (p q : Cslib.Modal.Formula ℕ) :
    QK.{0} (Formula.ofModal (n := 0) (Cslib.Modal.Formula.axiomK p q)) :=
  .modalAxiom (.distrib p q)

example (Λ : Set (Cslib.Modal.Formula ℕ)) (p : Cslib.Modal.Formula ℕ) (hp : p ∈ Λ) :
    Derivable.{0} Λ (Formula.box (Formula.ofModal (n := 0) p)) :=
  .nec (.modalAxiom (.extra hp))

-- Classical negated falsity belongs to QCl, so falsity is not syntactically satisfiable.
private theorem notBotClassical : QCl.{0} (Formula.neg (Formula.bot (n := 0))) := by
  refine ⟨trivial, ?_⟩
  intro Individual _ V w g h
  exact h

example : ¬ IsSatisfiable.{0} Cslib.Modal.Axioms.K .bot :=
  fun h => h (.classicalAxiom notBotClassical)

-- Generalization binds the newest slot; modus ponens works on the defined implication.
example (p : Formula 1) (hp : QK.{0} p) (himp : QK.{0} (p.imp p)) : QK.{0} (.all p) :=
  .gen (.mp himp hp)

example (p : Formula 1) (hp : QK.{0} p) (σ : Formula.PredicateSubstitution 1) :
    QK.{0} (p.substPred σ id) := .subst σ hp

example (p : Cslib.Modal.Formula ℕ) :
    model.Satisfies false (Formula.ofModal (n := 0) p) Fin.elim0 ↔
      model.propositional.Satisfies false p :=
  model.satisfies_ofModal p false Fin.elim0

-- GL has no loops, but the reflexive closure used for Grz does.
private theorem unitGL : IsGLFrame Unit (fun _ _ => False) := by
  refine ⟨?_, ?_, ⟨fun x => Acc.intro x (fun _ h => h.elim)⟩⟩
  · intro _ h
    exact h
  · intro _ _ _ h _
    exact h

example : IsGrzFrame Unit (fun _ _ => True) := by
  refine ⟨fun _ _ => False, unitGL, ?_⟩
  intro x y
  simp [Subsingleton.elim x y]

end Cslib.Modal.Quantified
