/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.Datalog.Fixpoint

/-!
# A Datalog program has a minimum model containing its input

For a safe Datalog program `P` and a finite input `I`, the bounded construction `B(P, I)` (the
facts of `I` with every possible intensional fact over a list of values containing the entries of
`I` and the constants of `P`) is a model of `P` containing `I`; the intersection of all models of
`P` containing `I` is the minimum model `P(I)`; its facts draw their entries from that list; and
it agrees with `I` on every relation that heads no rule of `P`. This module states the four facts
together; they are proved in `CSLibExt.Databases.Datalog.Fixpoint`.

Source: S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995;
authors' web edition <http://webdam.inria.fr/Alice/pdfs/all.pdf>, Definition 12.2.1,
Lemma 12.2.2 and Theorem 12.2.3 (pp. 279–281).
-/

@[expose] public section

namespace Cslib.Databases.Datalog

open Cslib.Databases.ConjunctiveQueries.WithConstants

/-- **A Datalog program has a minimum model containing its input.** Let `P` be a safe program,
`I` a finite set of facts and `A` a list of values containing every entry of every fact of `I`
and every constant of `P`. Then

1. the bounded construction `I ∪ P.possibleIDB A` is a model of `P` containing `I`;
2. `P.minModel I`, the intersection of all models of `P` containing `I`, is the least model of
   `P` containing `I`;
3. every entry of every fact of `P.minModel I` is in `A`; and
4. `P.minModel I` agrees with `I` on every relation that heads no rule of `P`.

Source: S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995;
authors' web edition <http://webdam.inria.fr/Alice/pdfs/all.pdf>, Definition 12.2.1,
Lemma 12.2.2 and Theorem 12.2.3 (pp. 279–281). -/
theorem Program.minModel_properties (P : Program) (hP : P.Safe) (I : Finset Fact) (A : List ℕ)
    (hI : ∀ f ∈ I, ∀ c ∈ f.2, c ∈ A) (hA : ∀ R ∈ P, ∀ c ∈ R.query.consts, c ∈ A) :
    ((↑I : Set Fact) ⊆ ↑I ∪ ↑(P.possibleIDB A) ∧ P.IsModel (↑I ∪ ↑(P.possibleIDB A))) ∧
      IsLeast {K | ↑I ⊆ K ∧ P.IsModel K} (P.minModel ↑I) ∧
      (∀ f ∈ P.minModel ↑I, ∀ c ∈ f.2, c ∈ A) ∧
      ∀ f : Fact, ¬ P.IsIDB f.1 → (f ∈ P.minModel ↑I ↔ f ∈ I) :=
  ⟨⟨Set.subset_union_left, P.isModel_union_possibleIDB hP I A hI hA⟩, P.isLeast_minModel ↑I,
    fun f hf => P.tuple_mem_of_mem_minModel hP I A hI hA f hf,
    fun f hf => ⟨fun hm => by_contra fun hfI => hf (P.isIDB_of_mem_minModel_of_not_mem ↑I f hm hfI),
      fun hfI => P.subset_minModel ↑I hfI⟩⟩

end Cslib.Databases.Datalog
