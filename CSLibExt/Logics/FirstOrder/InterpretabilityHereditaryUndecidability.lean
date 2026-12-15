/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.ModelTheory.Complexity

/-!
# Theories of classes of structures and their quantifier-alternation fragments

Undecidability travels between theories, and the notions that carry it need the vocabulary of
classes of structures. This module gives that vocabulary: the theory of a class, its finite
members, a class holding a theory, and the quantifier-alternation fragments `Σ k` and `Π k` of
the theory of a class. Nies's hereditary undecidability of a set of sentences is already
`Cslib.Logic.SentenceFragments.HereditarilyUndecidable`, in
`CSLibExt.Logics.FirstOrder.HereditaryUndecidability`, whose namespace this module shares; no
declaration here needs it, so it is not imported.

Willard's ordering of theories by uniform interpretability is not here. He takes uniform
interpretability from Burris and McKenzie and from McKenzie and Valeriote and does not restate
it, so defining his `T₁ ≤ T₂` needs one of those definitions; an ordering relative to an
unspecified relation would not be his.

## References

* R. Willard, "Hereditary undecidability of some theories of finite structures", *Journal of
  Symbolic Logic* 59(4):1254–1262, 1994, read in the author's open-access copy, whose pages are
  numbered 1–13: Section 1, p. 1 for the standing convention and the ordering `≤`, p. 2 for
  hereditary undecidability, and p. 3 for `𝒦fin`.
* A. Nies, "Undecidable fragments of elementary theories", *Algebra Universalis* 35(1):8–33,
  1996, read in the author's open-access copy of the journal pages: Section 1, p. 8 for the
  `Σ k` and `Π k` formulas, p. 10 for hereditary undecidability of a set of sentences, and the
  Conventions on p. 11 for `Th(C)`, `F-C` and `Σ k-Th(C)`.
-/

@[expose] public section

namespace Cslib.Logic.SentenceFragments

open FirstOrder FirstOrder.Language FirstOrder.Language.Theory

universe u v

/-- **A class of structures.** A property of a type together with an `L`-structure on it, which
is how a class of `L`-structures is given here; the structure is an explicit argument, so that
one type may belong to the class with several structures on it.

Source: introduced here. R. Willard, "Hereditary undecidability of some theories of finite
structures", *Journal of Symbolic Logic* 59(4), 1994, Section 1, p. 1 of the author's copy,
speaks of classes of structures without fixing how one is given. -/
def StructureClass (L : Language) : Type _ :=
  (M : Type u) → L.Structure M → Prop

/-- **The theory of a class of structures.** `Th 𝒦` is the set of sentences true in every
member of `𝒦`.

Source: A. Nies, "Undecidable fragments of elementary theories", *Algebra Universalis* 35(1),
1996, Conventions at the end of Section 1, p. 11: "Th(C) denotes the set of sentences in the
language L which hold in every structure in C". R. Willard, "Hereditary undecidability of some
theories of finite structures", *Journal of Symbolic Logic* 59(4), 1994, Section 1, writes
`Th(𝒦₁)` without defining it. -/
def theoryOfClass {L : Language} (𝒦 : StructureClass.{u} L) : L.Theory :=
  {φ : L.Sentence | ∀ (M : Type u) (inst : L.Structure M), 𝒦 M inst → @Sentence.Realize L M inst φ}

/-- **The finite members of a class.** `𝒦.finitePart`, written `𝒦_fin` in the source, holds of
exactly the finite members of `𝒦`.

Source: R. Willard, "Hereditary undecidability of some theories of finite structures", *Journal
of Symbolic Logic* 59(4), 1994, Section 1, p. 3 of the author's copy: "for a class `K` let
`Kfin` denote the class of finite members of `K`"; A. Nies, "Undecidable fragments of
elementary theories", *Algebra Universalis* 35(1), 1996, Conventions, p. 11, writes `F-C` for
the same class. -/
def StructureClass.finitePart {L : Language} (𝒦 : StructureClass.{u} L) : StructureClass.{u} L :=
  fun M inst => 𝒦 M inst ∧ Finite M

/-- **A theory holds of a class.** Every member of `𝒦` is a model of `T`, which is Willard's
`𝒦 ⊆ Mod(T)`.

Source: R. Willard, "Hereditary undecidability of some theories of finite structures", *Journal
of Symbolic Logic* 59(4), 1994, Section 1, p. 1 of the author's copy, "there exists
`𝒦₁ ⊆ Mod(T₁)`". -/
def StructureClass.ModelsTheory {L : Language} (𝒦 : StructureClass.{u} L) (T : L.Theory) : Prop :=
  ∀ (M : Type u) (inst : L.Structure M), 𝒦 M inst → ∀ φ ∈ T, @Sentence.Realize L M inst φ

mutual

/-- **Σ k formulas**, by alternating blocks of quantifiers over a quantifier-free matrix: a
quantifier-free formula is `Σ 0`, and a `Σ (k + 1)` formula is a block of existential
quantifiers over a `Π k` formula. A block may be empty, so the classes are cumulative and the
source's count of alternating blocks is the largest one needed. This is a property of
first-order syntax, not the arithmetical hierarchy on predicates of numbers, which is
`Cslib.Computability.Decidability.IsSigma`.

Source: A. Nies, "Undecidable fragments of elementary theories", *Algebra Universalis* 35(1),
1996, Section 1, p. 8: a formula is `Σ k` if it consists of `k` alternating blocks of quantifiers
starting with `∃` followed by a quantifier-free formula. Allowing a block to be empty is this
module's convention. -/
inductive IsSigmaFormula {L : Language} {α : Type v} : ℕ → ∀ {n : ℕ}, L.BoundedFormula α n → Prop
  /-- A quantifier-free formula is `Σ 0`. -/
  | qf {n : ℕ} {φ : L.BoundedFormula α n} : φ.IsQF → IsSigmaFormula 0 φ
  /-- A `Π k` formula begins a `Σ (k + 1)` formula, whose existential block may be empty. -/
  | ofIsPi {k n : ℕ} {φ : L.BoundedFormula α n} : IsPiFormula k φ → IsSigmaFormula (k + 1) φ
  /-- An existential quantifier extends the block of a `Σ (k + 1)` formula. -/
  | ex {k n : ℕ} {φ : L.BoundedFormula α (n + 1)} :
      IsSigmaFormula (k + 1) φ → IsSigmaFormula (k + 1) φ.ex

/-- **Π k formulas**, the same alternation with the quantifiers exchanged: a quantifier-free
formula is `Π 0`, and a `Π (k + 1)` formula is a block of universal quantifiers over a `Σ k`
formula, whose block may again be empty.

Source: A. Nies, "Undecidable fragments of elementary theories", *Algebra Universalis* 35(1),
1996, Section 1, p. 8: a formula is `Π k` if it consists of `k` alternating blocks of quantifiers
starting with `∀` followed by a quantifier-free formula. Allowing a block to be empty is this
module's convention. -/
inductive IsPiFormula {L : Language} {α : Type v} : ℕ → ∀ {n : ℕ}, L.BoundedFormula α n → Prop
  /-- A quantifier-free formula is `Π 0`. -/
  | qf {n : ℕ} {φ : L.BoundedFormula α n} : φ.IsQF → IsPiFormula 0 φ
  /-- A `Σ k` formula begins a `Π (k + 1)` formula, whose universal block may be empty. -/
  | ofIsSigma {k n : ℕ} {φ : L.BoundedFormula α n} : IsSigmaFormula k φ → IsPiFormula (k + 1) φ
  /-- A universal quantifier extends the block of a `Π (k + 1)` formula. -/
  | all {k n : ℕ} {φ : L.BoundedFormula α (n + 1)} :
      IsPiFormula (k + 1) φ → IsPiFormula (k + 1) φ.all

end

/-- **The `Σ k` fragment of the theory of a class**: the `Σ k` sentences true in every member
of `𝒦`.

Source: A. Nies, "Undecidable fragments of elementary theories", *Algebra Universalis* 35(1),
1996, Conventions at the end of Section 1, p. 11, which writes `Σ k-Th(C)` for
`Σ k ∩ Th(C)`. -/
def sigmaTheoryOfClass {L : Language} (k : ℕ) (𝒦 : StructureClass.{u} L) : L.Theory :=
  {φ ∈ theoryOfClass 𝒦 | IsSigmaFormula k φ}

/-- **The `Π k` fragment of the theory of a class**: the `Π k` sentences true in every member
of `𝒦`.

Source: A. Nies, "Undecidable fragments of elementary theories", *Algebra Universalis* 35(1),
1996, Conventions at the end of Section 1, p. 11, which writes `Π k-Th(C)` for the same
intersection with the `Π k` sentences. -/
def piTheoryOfClass {L : Language} (k : ℕ) (𝒦 : StructureClass.{u} L) : L.Theory :=
  {φ ∈ theoryOfClass 𝒦 | IsPiFormula k φ}

end Cslib.Logic.SentenceFragments
