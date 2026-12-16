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

A fragment of first-order logic is a *conservative reduction class* when the satisfiability
problem of first-order logic reduces to membership in the fragment: some computable map carries
a sentence of any finite vocabulary to a sentence of the fragment, preserving both
satisfiability and finite satisfiability. Undecidability of satisfiability, on arbitrary and on
finite structures, transfers to such a fragment from the full logic.

Two clauses give the notion its content, and both are stated here rather than left to a caller.

The input ranges over every finite vocabulary, not only the fragment's own. The source's
reduction crosses vocabularies, carrying a logic with two unary function symbols into a fragment
with two binary relation symbols, and the undecidability it transfers is that of the whole of
first-order logic rather than of one signature. Fixing the input vocabulary to the target's
would make the notion nearly empty, since the identity map would then qualify the full logic of
every language, decidable ones included.

Computability is on the fixed structural coding
`FirstOrder.Language.Theory.FiniteAlphabet.codeSentence` of each finitely presented signature,
the coding this library's undecidability results use. A caller-supplied encoding would admit a
numbering chosen by satisfiability class, under which a fragment holding an unsatisfiable
sentence, a satisfiable sentence with no finite model and a sentence with a finite model would
qualify however simple it was.

This file states the notion. The fragments the source shows to be conservative reduction
classes, and that they are, are not stated here.

## References

* [B. ten Cate and L. Segoufin, *Unary negation* (§7.3)][tencate2013unary]
-/

@[expose] public section

open FirstOrder

namespace CSLibExt.Logics.FirstOrder

open FirstOrder.Language.Theory

variable {L : Language}

/-- **A sentence with a finite model.** Some nonempty finite structure satisfies `φ`. Mathlib's
`Theory.IsSatisfiable` is the corresponding unrestricted notion, while
`Theory.IsFinitelySatisfiable` means something else, that every finite subtheory is satisfiable.

Source: introduced here. -/
def HasFiniteModel (φ : L.Sentence) : Prop :=
  ∃ (M : Type) (_ : L.Structure M), Nonempty M ∧ Finite M ∧ @Language.Sentence.Realize L M _ φ

/-- **A conservative reduction class.** Relative to a finitely presented signature `A` for the
target language `L`, a class `Fragment` of sentences of `L` is a conservative reduction class
when every finitely presented signature `B`, of any language `K`, admits a map `f` of `K`'s
sentences into the class that preserves satisfiability and finite satisfiability and is
computable: some computable `g : ℕ → ℕ` carries `B`'s code of each sentence to `A`'s code of its
image.

Source: the notion of [B. ten Cate and L. Segoufin, *Unary negation* (Logical Methods in
Computer Science 9(3), paper 25, 2013, §7.3, p. 43)][tencate2013unary], recalled there as a
computable map from the formulas of first-order logic at large into the fragment that preserves
satisfiability and unsatisfiability and their finite counterparts. The quantification over the
input signature is how that "at large" is read here, and matches the source's own reduction,
which crosses vocabularies (§7.3, Theorem 7.1, p. 44). -/
def IsConservativeReductionClass.{u, v} (A : FiniteAlphabet L) (Fragment : L.Sentence → Prop) :
    Prop :=
  ∀ {K : Language.{u, v}} (B : FiniteAlphabet K), ∃ f : K.Sentence → L.Sentence,
    (∃ g : ℕ → ℕ, Computable g ∧ ∀ φ, g (B.codeSentence φ) = A.codeSentence (f φ)) ∧
    (∀ φ, Fragment (f φ)) ∧
    (∀ φ, ({φ} : K.Theory).IsSatisfiable ↔ ({f φ} : L.Theory).IsSatisfiable) ∧
    (∀ φ, HasFiniteModel φ ↔ HasFiniteModel (f φ))

end CSLibExt.Logics.FirstOrder
