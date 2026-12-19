/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.Datalog.Fixpoint

/-!
# Least model equals least fixpoint for Datalog

For a Datalog program `P` and a finite input `I` over relations that head no rule of `P`, the
minimum model `P(I)` is the least fixpoint of the immediate consequence operator `T_P` containing
`I`, it is the union of the iterates of `T_P` from `I`, and for a safe program the iteration
stabilizes within as many steps as there are possible intensional facts. This module states the
three facts together; they are proved in `CSLibExt.Databases.Datalog.Fixpoint`.

Source: S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995
(authors' web edition <http://webdam.inria.fr/Alice/pdfs/all.pdf>), Theorems 12.3.2 and
12.3.4.
-/

@[expose] public section

namespace Cslib.Databases.Datalog

open Cslib.Databases.ConjunctiveQueries.WithConstants

/-- **Least model equals least fixpoint for Datalog.** Let `P` be a program and `I` a finite set
of facts none of whose relations heads a rule of `P`. Then

1. the minimum model `P.minModel I` is the least fixpoint of `T_P` containing `I`;
2. it is the union over `n` of the iterates `T_P^n(I)`; and
3. if `P` is safe and the list `A` contains every entry of every fact of `I` and every constant
   of `P`, then `T_P^n(I) = P.minModel I` for every `n` at least the number of possible
   intensional facts over `A` (`Program.possibleIDB`).

Source: S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995
(authors' web edition <http://webdam.inria.fr/Alice/pdfs/all.pdf>), Theorems 12.3.2 and
12.3.4. -/
theorem Program.minModel_eq_lfp_T (P : Program) {I : Finset Fact}
    (hI : ∀ f ∈ I, ¬ P.IsIDB f.1) :
    IsLeast {K | ↑I ⊆ K ∧ P.T K = K} (P.minModel ↑I) ∧
      P.minModel ↑I = ⨆ n, P.T^[n] ↑I ∧
      (P.Safe → ∀ A : List ℕ, (∀ f ∈ I, ∀ c ∈ f.2, c ∈ A) →
        (∀ R ∈ P, ∀ c ∈ R.query.consts, c ∈ A) →
        ∀ n, (P.possibleIDB A).card ≤ n → P.T^[n] ↑I = P.minModel ↑I) := by
  have hI' : ∀ f ∈ (↑I : Set Fact), ¬ P.IsIDB f.1 := fun f hf => hI f hf
  refine ⟨P.isLeast_minModel_fixedPoints_T hI', P.minModel_eq_iSup_iterate_T hI',
    fun hP A hIA hA n hn => ?_⟩
  rw [P.iterate_T_eq_iterate_immConseq hI' n, P.iterate_immConseq_eq_lfp hP I A hIA hA hn,
    P.lfp_immConseq_eq_minModel]

end Cslib.Databases.Datalog
