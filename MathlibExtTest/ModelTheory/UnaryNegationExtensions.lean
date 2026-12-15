/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.ModelTheory.UnaryNegationExtensions

open FirstOrder UnaryNegation

namespace UnaryNegationExtensionsTest

private inductive Rel : ℕ → Type
  | edge : Rel 2

private def L : Language.{0, 0} := ⟨fun _ ↦ Empty, Rel⟩

private instance : L.Structure Bool where
  funMap f _ := Empty.elim f
  RelMap
    | Rel.edge, s => s 0 = false ∧ s 1 = true

/-- `x ≠ y`, the formula UNFO lacks and `UNFO`<sup>`≠`</sup> has. -/
private def inequality {p : ℕ} : Formula L p 2 := .neg (.equal 0 1)

/-- A negated relational atom, the formula `UNFO`<sup>`¬`</sup> has. -/
private def negatedAtom {p : ℕ} : Formula L p 2 := .neg (.rel Rel.edge id)

example : (inequality (p := 0)).WellFormedNeq := by
  simp [inequality, Formula.WellFormedNeq]

example : (negatedAtom (p := 0)).WellFormedNegAtom := by
  simp [negatedAtom, Formula.WellFormedNegAtom]

/-- A negated atom of two free variables is outside `UNFO`<sup>`≠`</sup>: only equalities are
exempt from the unary-negation restriction there. -/
example : ¬ (negatedAtom (p := 0)).WellFormedNeq := by
  intro h
  have h0 : (0 : Fin 2) ∈ Set.range (id : Fin 2 → Fin 2) := ⟨0, rfl⟩
  have h1 : (1 : Fin 2) ∈ Set.range (id : Fin 2 → Fin 2) := ⟨1, rfl⟩
  exact (by decide : (0 : Fin 2) ≠ 1) (h.1 h0 h1)

/-- An inequality of two free variables is outside `UNFO`<sup>`¬`</sup>, symmetrically. -/
example : ¬ (inequality (p := 0)).WellFormedNegAtom := by
  intro h
  have h0 : (0 : Fin 2) ∈ ({0, 1} : Set (Fin 2)) := Or.inl rfl
  have h1 : (1 : Fin 2) ∈ ({0, 1} : Set (Fin 2)) := Or.inr rfl
  exact (by decide : (0 : Fin 2) ≠ 1) (h.1 h0 h1)

/-- Both extensions keep the fragment free of fixed points and predicate variables. -/
example : ¬ (Formula.lfp (L := L) (p := 0) (n := 1) (.equal 0 0) 0).WellFormedNeq := id

example : ¬ (Formula.lfp (L := L) (p := 0) (n := 1) (.equal 0 0) 0).WellFormedNegAtom := id

/-- A binary fixed point: the reflexive pairs, as a non-monadic operator of arity two. Its body
has no occurrence of the bound predicate, so the polarity condition holds. -/
private def binaryFixpoint : NonMonadic L (fun _ : Fin 0 => 0) 2 :=
  .lfp (k := 2) (.equal 0 1) id

example : binaryFixpoint.WellFormed := by
  constructor
  · trivial
  · trivial

/-- Its realization: the pair `(v 0, v 1)` lies in every set of pairs closed under the body, so
in particular the two entries are equal. -/
example (v : Fin 2 → Bool) (h : binaryFixpoint.Realize (fun j => Fin.elim0 j) v) : v 0 = v 1 := by
  have := h {u | u 0 = u 1} (fun u hu => hu)
  simpa using this

/-- A conservative reduction class contains the image of its own map. -/
example (Fragment : L.Sentence → Prop) (h : IsConservativeReductionClass L Fragment)
    (φ : L.Sentence) : ∃ ψ, Fragment ψ ∧ (HasModel φ ↔ HasModel ψ) := by
  obtain ⟨f, hf, hsat, _⟩ := h
  exact ⟨f φ, hf φ, hsat φ⟩

/-- The class of all sentences is a conservative reduction class, by the identity. -/
example : IsConservativeReductionClass L (fun _ => True) :=
  ⟨id, fun _ => trivial, fun _ => Iff.rfl, fun _ => Iff.rfl⟩

end UnaryNegationExtensionsTest
