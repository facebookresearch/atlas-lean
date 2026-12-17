/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Propositional.PropositionalCalculus
public import Mathlib.Data.Set.Finite.Basic

/-!
# Characterization of propositional calculi with modus ponens and substitution

The basic facts about the calculi of `CSLibExt.Logics.Propositional.PropositionalCalculus`, in
one statement: finite axiom sets, the theorem set as the least set of formulas that contains the
axioms and is closed under modus ponens and uniform substitution, the comparison preorder, the
intuitionistic and classical implicational axioms, and the four recognizing problems of Bokov as
comparisons of theorem sets.

## Main results

* `Cslib.Logic.PropositionalCalculusWanted.propositionalCalculus_characterization`.
-/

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
-- The finite-signature hypothesis is part of the source's setting; the proof does not need it.
@[nolint unusedArguments]
theorem propositionalCalculus_characterization (L : Language)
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
      RecognizesCompleteness P₀ P ↔ P₀ ≤ P.val) := by
  refine ⟨fun P => ⟨P.axioms.finite_toSet, fun _ => Iff.rfl, fun _ hA => Derives.axiom hA,
    fun _ _ hA hAB => Derives.mp hA hAB, fun _ σ hA => Derives.subst σ hA,
    fun S hax hmp hsub A hA => ?_⟩, fun _ _ => Iff.rfl, ⟨rfl, rfl⟩,
    fun _ _ => ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩, fun _ _ => Iff.rfl⟩
  change P.Derives A at hA
  induction hA with
  | «axiom» hm => exact hax _ hm
  | mp _ _ ha hab => exact hmp _ _ ha hab
  | subst σ _ ha => exact hsub _ σ ha

end Cslib.Logic.PropositionalCalculusWanted
