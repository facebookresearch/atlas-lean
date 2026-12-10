/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import WantedExt.TheoryOfComputation.ConstraintSatisfactionWanted
public import MathlibExt.Combinatorics.SimpleGraph.AlgebraicGraphTheory.Homomorphisms
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Set.Function

@[expose] public section

namespace MetaMathlibExt.Complexity.CSP

/-- The distinct images of the elements of a finite structure's domain. -/
def endomorphismImage (A : FinRelStruct) (e : ℕ → ℕ) : Finset ℕ :=
  (Finset.range A.2.1).image e

/-- A finite relational structure is a core when every endomorphism is bijective on its domain. -/
def IsCore (A : FinRelStruct) : Prop :=
  ∀ e : ℕ → ℕ, IsHom A A e →
    Set.BijOn e {x | x < A.2.1} {x | x < A.2.1}

/-- An automorphism is an endomorphism with a homomorphic inverse on the finite domain. -/
def IsAutomorphism (A : FinRelStruct) (e : ℕ → ℕ) : Prop :=
  IsHom A A e ∧ ∃ g : ℕ → ℕ, IsHom A A g ∧
    (∀ x, x < A.2.1 → g (e x) = x) ∧
    (∀ x, x < A.2.1 → e (g x) = x)

/-- An endomorphism has minimum image size among all endomorphisms of the structure. -/
def IsMinimumImageEndomorphism (A : FinRelStruct) (e : ℕ → ℕ) : Prop :=
  IsHom A A e ∧ ∀ f : ℕ → ℕ, IsHom A A f →
    (endomorphismImage A e).card ≤ (endomorphismImage A f).card

/-- `i` identifies `C` with the substructure of `A` induced on `e`'s finite-domain image. -/
def IsInducedImage (A C : FinRelStruct) (e i : ℕ → ℕ) : Prop :=
  StructWellFormed C ∧ C.1 = A.1 ∧
    Set.BijOn i {x | x < C.2.1} (endomorphismImage A e : Set ℕ) ∧
    ∀ s, s < C.1.length → ∀ t : List ℕ,
      t.length = C.1.getD s 0 → (∀ x ∈ t, x < C.2.1) →
      (t ∈ C.2.2.getD s [] ↔ t.map i ∈ A.2.2.getD s [])

/-- A core of `A` is a core induced on the image of a minimum-image endomorphism of `A`. -/
def HasCore (A C : FinRelStruct) : Prop :=
  StructWellFormed A ∧ IsCore C ∧
    ∃ e i : ℕ → ℕ, IsMinimumImageEndomorphism A e ∧ IsInducedImage A C e i

/-- Two finite relational structures are homomorphically equivalent if maps exist both ways. -/
def HomomorphicallyEquivalent (A B : FinRelStruct) : Prop :=
  HomExists A B ∧ HomExists B A

/-- **Existence of cores of a finite relational structure.** For a finite well-formed
structure `A`, a bijective endomorphism is equivalently an automorphism. Minimum-image
endomorphisms exist; each of their images admits an induced structure, and every such
induced structure is a core of `A`.

The existing representation has a finite nonempty domain and a finite signature whose
arities are positive. Bijectivity and inverses concern only that domain. The definition
extends the graph core notion `SimpleGraph.HasCore` to finite relational structures.

Sources: Dmitriy Zhuk, "A Proof of the CSP Dichotomy Conjecture", FOCS (2017), Journal of
the ACM (2020), arXiv:1704.01914; Andrei Bulatov, Peter Jeavons and Andrei Krokhin,
"Classifying the Complexity of Constraints Using Finite Algebras", SIAM Journal on
Computing 34(3) (2005). -/
public theorem_wanted cores_of_finite_relational_structures
    (A : FinRelStruct) (hA : StructWellFormed A) :
    (∀ e : ℕ → ℕ, IsHom A A e →
      (Set.BijOn e {x | x < A.2.1} {x | x < A.2.1} ↔ IsAutomorphism A e)) ∧
    (∃ e : ℕ → ℕ, IsMinimumImageEndomorphism A e) ∧
    ∀ e : ℕ → ℕ, IsMinimumImageEndomorphism A e →
      (∃ (C : FinRelStruct) (i : ℕ → ℕ), IsInducedImage A C e i) ∧
      ∀ (C : FinRelStruct) (i : ℕ → ℕ), IsInducedImage A C e i →
        HasCore A C

end MetaMathlibExt.Complexity.CSP
