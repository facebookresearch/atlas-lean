/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.FinitelyUndecidable

/-!
# Conservative reduction classes

A fragment of first-order logic is a *conservative reduction class* when some computable map
sends every sentence to one in the fragment with the same satisfiability and the same finite
satisfiability. Undecidability of satisfiability, on arbitrary and on finite structures,
transfers to such a fragment from the full logic.

Computability is the defining clause, so it is stated here rather than left to the caller: the
map is computable on the fixed structural coding
`FirstOrder.Language.Theory.FiniteAlphabet.codeSentence` of a finitely presented signature, the
same coding this library's undecidability results use. A caller-supplied encoding would admit a
numbering chosen by satisfiability class, under which every fragment with a satisfiable, an
unsatisfiable and a finitely satisfiable member would qualify.

This file states the notion. The fragments the source shows to be conservative reduction
classes, and that they are, are not stated here.

## References

* B. ten Cate and L. Segoufin, *Unary negation*, Logical Methods in Computer Science 9(3), paper
  25, 2013, Section 7.3, <https://doi.org/10.2168/LMCS-9(3:25)2013>; numbering of
  arXiv:1309.2069v2.
-/

@[expose] public section

open FirstOrder

namespace CSLibExt.Logics.FirstOrder

open FirstOrder.Language.Theory

variable {L : Language}

/-- `φ` has a finite model: some nonempty finite structure satisfies it. Mathlib's
`Theory.IsSatisfiable` is the corresponding unrestricted notion, and
`Theory.IsFinitelySatisfiable` means something else, that every finite subtheory is
satisfiable.

Introduced here. -/
def HasFiniteModel (φ : L.Sentence) : Prop :=
  ∃ (M : Type) (_ : L.Structure M), Nonempty M ∧ Finite M ∧ @Language.Sentence.Realize L M _ φ

/-- **A conservative reduction class.** Relative to a finitely presented signature `A`, a class
`Fragment` of sentences of `L` is a conservative reduction class when some map `f` into the
class preserves satisfiability and finite satisfiability and is computable on `A`'s fixed coding
of sentences: some computable `g : ℕ → ℕ` sends the code of each `φ` to the code of `f φ`.

Source: ten Cate and Segoufin, Unary negation, Section 7.3, p. 43: "a fragment of first-order
logic is called a conservative reduction class if there is a computable map from arbitrary
first-order formulas to formulas in the fragment, which preserves (un)satisfiability as well as
finite (un)satisfiability." The source's map takes formulas of an arbitrary vocabulary into the
fragment; here both sides are sentences of the one language `L`. -/
def IsConservativeReductionClass (A : FiniteAlphabet L) (Fragment : L.Sentence → Prop) : Prop :=
  ∃ f : L.Sentence → L.Sentence,
    (∃ g : ℕ → ℕ, Computable g ∧ ∀ φ, g (A.codeSentence φ) = A.codeSentence (f φ)) ∧
    (∀ φ, Fragment (f φ)) ∧
    (∀ φ, ({φ} : L.Theory).IsSatisfiable ↔ ({f φ} : L.Theory).IsSatisfiable) ∧
    (∀ φ, HasFiniteModel φ ↔ HasFiniteModel (f φ))

end CSLibExt.Logics.FirstOrder
