/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.LogicProgramming.NormalProgram.Basic

/-!
# Splitting sets of finite ground normal programs

A set `U` of atoms splits a finite ground normal program when every rule whose head lies in `U`
has all its positive and negated body atoms in `U`.
-/

@[expose] public section

namespace Cslib.LogicProgramming.NormalProgram

/-- A splitting-set predicate together with its defining equivalence: a set `U` of atoms splits a
finite ground normal program `P` exactly when every rule `r ∈ P` with `r.head ∈ U` has all its
positive body atoms `r.pos` and all its negated body atoms `r.neg` in `U`. -/
structure SplittingSetSpec (α : Type*) where
  /-- Whether a set of atoms splits a finite ground normal program. -/
  isSplittingSet : NormalProgram α → Set α → Prop
  /-- `isSplittingSet P U` holds exactly when every rule `r ∈ P` with `r.head ∈ U` has every atom of
  `r.pos` and every atom of `r.neg` in `U`. -/
  isSplittingSet_iff : ∀ (P : NormalProgram α) (U : Set α),
    isSplittingSet P U ↔
      ∀ (r : GroundRule α), r ∈ P → r.head ∈ U →
        (∀ a ∈ r.pos, a ∈ U) ∧ (∀ a ∈ r.neg, a ∈ U)

/-- **Splitting sets of a finite ground normal program.** For a program `P` over atoms `α`,
a set `U : Set α` splits `P` exactly when every rule of `P` whose head belongs to `U` has
all its positive and negated body atoms in `U`. Finiteness of the program is supplied by
`NormalProgram α`; the set `U` is arbitrary. The predicate and this equivalence are
recorded together in `SplittingSetSpec`.

Sources: V. Lifschitz, "Foundations of logic programming", in G. Brewka (ed.),
*Principles of Knowledge Representation*, CSLI Publications, 1996, pp. 69–127, §3.4,
https://www.cs.utexas.edu/~vl/papers/flp.ps; V. Lifschitz and H. Turner,
"Splitting a logic program", *Proceedings of ICLP 1994*, MIT Press, 1994, §3,
https://www.cs.utexas.edu/~ai-lab/pubs/splitting.pdf. -/
def splittingSet (α : Type*) : SplittingSetSpec α where
  isSplittingSet P U :=
    ∀ (r : GroundRule α), r ∈ P → r.head ∈ U →
      (∀ a ∈ r.pos, a ∈ U) ∧ (∀ a ∈ r.neg, a ∈ U)
  isSplittingSet_iff _ _ := Iff.rfl

end Cslib.LogicProgramming.NormalProgram
