/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.FirstOrder.HereditaryUndecidability
public import Mathlib.ModelTheory.Complexity

/-!
# Interpretability and hereditary undecidability for classes of structures

Two notions carry undecidability from one theory to another. Willard orders theories by uniform
interpretability, `T₁ ≤ T₂`, and calls `T₁` hereditarily undecidable when every theory above it
is undecidable. Nies calls a set of sentences hereditarily undecidable when every set between
the valid members of it and it is undecidable; that notion is
`Cslib.Logic.SentenceFragments.HereditarilyUndecidable`, and this module adds what the page's
other clauses need: the theory of a class of structures, its finite members, the
quantifier-alternation fragments, and Willard's ordering.

Willard takes uniform interpretability from Burris and McKenzie and from McKenzie and Valeriote
and does not restate it, so the ordering here is relative to an interpretability relation given
as a parameter: `InterpretsBelow` says what the ordering adds to it, and a reader supplies the
notion of uniform interpretation.

## References

* R. Willard, "Hereditary undecidability of some theories of finite structures", *Journal of
  Symbolic Logic* 59(4):1254–1262, 1994, Section 1, p. 1254, read in the author's open-access
  copy: the standing convention on theories, the ordering `≤`, and hereditary undecidability.
* A. Nies, "Undecidable fragments of elementary theories", *Algebra Universalis* 35(1):8–33,
  1996, Section 1, read in the author's open-access copy: hereditary undecidability of a set of
  sentences, and the `Σ k` and `Π k` formulas.
-/

@[expose] public section

namespace Cslib.Logic.SentenceFragments

open FirstOrder FirstOrder.Language FirstOrder.Language.Theory

universe u v

/-- **A class of structures.** A property of a type together with an `L`-structure on it, which
is how a class of `L`-structures is given here; the structure is an explicit argument, so that
one type may belong to the class with several structures on it.

Source: introduced here. R. Willard, "Hereditary undecidability of some theories of finite
structures", *Journal of Symbolic Logic* 59(4), 1994, Section 1, p. 1254, speaks of classes of
structures without fixing how one is given. -/
def StructureClass (L : Language) : Type _ :=
  (M : Type u) → L.Structure M → Prop

/-- **The theory of a class of structures.** `Th 𝒦` is the set of sentences true in every
member of `𝒦`.

Source: R. Willard, "Hereditary undecidability of some theories of finite structures", *Journal
of Symbolic Logic* 59(4), 1994, Section 1, p. 1254, which writes `Th(𝒦)` for the first-order
sentences true in every member of `𝒦`. -/
def theoryOfClass {L : Language} (𝒦 : StructureClass.{u} L) : L.Theory :=
  {φ : L.Sentence | ∀ (M : Type u) (inst : L.Structure M), 𝒦 M inst → @Sentence.Realize L M inst φ}

/-- **The finite members of a class.** `𝒦.finitePart`, written `𝒦_fin` in the source, holds of
exactly the finite members of `𝒦`.

Source: R. Willard, "Hereditary undecidability of some theories of finite structures", *Journal
of Symbolic Logic* 59(4), 1994, Section 2, p. 1255: "for a class `𝒦` let `𝒦fin` denote the
class of finite members of `𝒦`". -/
def StructureClass.finitePart {L : Language} (𝒦 : StructureClass.{u} L) : StructureClass.{u} L :=
  fun M inst => 𝒦 M inst ∧ Finite M

/-- **A theory holds of a class.** Every member of `𝒦` is a model of `T`, which is Willard's
`𝒦 ⊆ Mod(T)`.

Source: R. Willard, "Hereditary undecidability of some theories of finite structures", *Journal
of Symbolic Logic* 59(4), 1994, Section 1, p. 1254, "there exists `𝒦₁ ⊆ Mod(T₁)`". -/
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
1996, Section 1: a formula is `Σ k` if it consists of `k` alternating blocks of quantifiers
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
1996, Section 1: a formula is `Π k` if it consists of `k` alternating blocks of quantifiers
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
1996, Section 1, which writes `Σ k-Th(𝒞)` for the set of `Σ k` sentences of `Th(𝒞)`. -/
def sigmaTheoryOfClass {L : Language} (k : ℕ) (𝒦 : StructureClass.{u} L) : L.Theory :=
  {φ ∈ theoryOfClass 𝒦 | IsSigmaFormula k φ}

/-- **The `Π k` fragment of the theory of a class**: the `Π k` sentences true in every member
of `𝒦`.

Source: A. Nies, "Undecidable fragments of elementary theories", *Algebra Universalis* 35(1),
1996, Section 1, which writes `Π k-Th(𝒞)` for the set of `Π k` sentences of `Th(𝒞)`. -/
def piTheoryOfClass {L : Language} (k : ℕ) (𝒦 : StructureClass.{u} L) : L.Theory :=
  {φ ∈ theoryOfClass 𝒦 | IsPiFormula k φ}

/-- **Willard's interpretability ordering**, `T₁ ≤ T₂` for the uniform-interpretation notion
`UI`: there is a class `𝒦₁` of models of `T₁` whose theory is `T₁` and whose members are
uniformly interpretable in the models of `T₂`. The relation `UI` holds of a class of
`L₁`-structures and an `L₂`-theory when the members of the class are uniformly interpretable by
formulas in the models of the theory; Willard takes that notion, a variant of Rabin's method
allowing parameters and definable factor relations, from Burris and McKenzie and from McKenzie
and Valeriote, and does not restate it, so it is a parameter here rather than a definition.

Source: R. Willard, "Hereditary undecidability of some theories of finite structures", *Journal
of Symbolic Logic* 59(4), 1994, Section 1, p. 1254: "We write `T₁ ≤ T₂` to mean there exists
`𝒦₁ ⊆ Mod(T₁)` such that `Th(𝒦₁) = T₁` and the members of `𝒦₁` are uniformly interpretable by
formulas in the models of `T₂`." -/
def InterpretsBelow {L₁ L₂ : Language} (UI : StructureClass.{u} L₁ → L₂.Theory → Prop)
    (T₁ : L₁.Theory) (T₂ : L₂.Theory) : Prop :=
  ∃ 𝒦₁ : StructureClass.{u} L₁,
    𝒦₁.ModelsTheory T₁ ∧ theoryOfClass 𝒦₁ = T₁ ∧ UI 𝒦₁ T₂

/-- **Hereditary undecidability in Willard's sense.** Every theory above `T₁` in the ordering
is undecidable: for every language `L₂` with a finite alphabet and every `L₂`-theory `T₂` with
`T₁ ≤ T₂`, no machine decides `T₂`. The numbering of sentences is the finite-alphabet coding
that `DecidesSentenceSet` uses, and undecidability is asked of every such coding of `L₂`.

The source's standing convention, that theories are first-order and consistent but not
necessarily complete and have finite languages, is left to the user of the definition: it
restricts which `T₁` and `T₂` the notion is applied to, not what the notion says.

Source: R. Willard, "Hereditary undecidability of some theories of finite structures", *Journal
of Symbolic Logic* 59(4), 1994, Section 1, p. 1254: "any theory `T₁` satisfying (1) [`T₁ ≤ T₂ ⇒
T₂` is undecidable] is said to be hereditarily undecidable". Quantifying over the codings is
this module's reading of undecidability, matching `DecidesSentenceSet`. -/
def HereditarilyUndecidableBelow {L₁ : Language}
    (UI : ∀ {L₂ : Language}, StructureClass.{u} L₁ → L₂.Theory → Prop) (T₁ : L₁.Theory) : Prop :=
  ∀ (L₂ : Language) (A₂ : FiniteAlphabet L₂) (T₂ : L₂.Theory),
    InterpretsBelow (UI (L₂ := L₂)) T₁ T₂ → ¬ DecidesSentenceSet A₂ T₂

end Cslib.Logic.SentenceFragments
