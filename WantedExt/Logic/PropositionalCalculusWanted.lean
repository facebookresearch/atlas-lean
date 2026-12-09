/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.Propositional.PropositionalCalculus
public import Mathlib.Data.Set.Finite.Basic

@[expose] public section

open FirstOrder Cslib.Logic Cslib.Logic.PropositionalCalculus

namespace Cslib.Logic.PropositionalCalculusWanted

/-- Propositional calculi over a finite ranked connective signature containing implication have
finite axiom sets and the least theorem sets closed under modus ponens and uniform substitution.
Their comparison, intuitionistic and classical implicational bases, and recognizing problems are
as in Bokov, *Undecidable problems for propositional calculi with implication*, Section 2
(arXiv:1502.00978v1), and *Undecidability of the problem of recognizing axiomatizations for
propositional calculi with implication*, Section 2 (arXiv:1407.7010v1).

The signature hypothesis counts all connectives across all arities. Formulas use the infinite
variable set `ℕ`; relation symbols are unused. Finite axiom sets are represented by lists, and
the least-closure characterization makes their ordering and repetitions irrelevant. Completeness
uses a subtype to retain its input promise. -/
public theorem_wanted propositionalCalculus_characterization (L : Language)
    [Finite (Σ n : ℕ, L.Functions n)] (imp : L.Functions 2) :
    (∀ P : PropositionalCalculus imp,
      {A | A ∈ P.axioms}.Finite ∧
      (∀ A : L.Term ℕ, A ∈ P.theoremSet ↔ P.Derives A) ∧
      (∀ A ∈ P.axioms, P.Derives A) ∧
      (∀ A B : L.Term ℕ, P.Derives A → P.Derives (imp.apply₂ A B) → P.Derives B) ∧
      (∀ (A : L.Term ℕ) (σ : ℕ → L.Term ℕ), P.Derives A → P.Derives (A.subst σ)) ∧
      (∀ S : Set (L.Term ℕ),
        (∀ A ∈ P.axioms, A ∈ S) →
        (∀ A B : L.Term ℕ, A ∈ S → imp.apply₂ A B ∈ S → B ∈ S) →
        (∀ (A : L.Term ℕ) (σ : ℕ → L.Term ℕ), A ∈ S → A.subst σ ∈ S) →
        P.theoremSet ⊆ S)) ∧
    (∀ P Q : PropositionalCalculus imp, P ≤ Q ↔ P.theoremSet ⊆ Q.theoremSet) ∧
    (let x : implicationalLanguage.Term ℕ := .var 0
     let y : implicationalLanguage.Term ℕ := .var 1
     let z : implicationalLanguage.Term ℕ := .var 2
     let arr := implication.apply₂
     (intuitionisticImplicational implication).axioms =
       [arr x (arr y x), arr (arr x (arr y z)) (arr (arr x y) (arr x z))] ∧
     (classicalImplicational implication).axioms =
       [arr (arr (arr x y) x) x, arr x (arr y x),
        arr (arr x (arr y z)) (arr (arr x y) (arr x z))]) ∧
    (∀ P₀ P : PropositionalCalculus imp,
      (RecognizesDerivations P₀ P ↔ P ≤ P₀) ∧
      (RecognizesExtensions P₀ P ↔ P₀ ≤ P) ∧
      (RecognizesAxiomatizations P₀ P ↔ P.theoremSet = P₀.theoremSet)) ∧
    (∀ (P₀ : PropositionalCalculus imp) (P : {Q : PropositionalCalculus imp // Q ≤ P₀}),
      RecognizesCompleteness P₀ P ↔ P₀ ≤ P.val)

end Cslib.Logic.PropositionalCalculusWanted
