/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Decidability.StringRewriting
public import Mathlib.Algebra.FreeMonoid.FreeSemigroup
public import Mathlib.Algebra.PresentedMonoid.Basic
public import Mathlib.Algebra.Group.Subsemigroup.Basic
public import Mathlib.Basic.Finite.Defs

@[expose] public section

set_option autoImplicit false

universe u v w

namespace MathlibExt.GroupTheory.SemigroupPresentationsWordProblemWanted

/-- The defining pairs of an indexed semigroup presentation. -/
def definingRelations {A : Type u} {I : Type v}
    (R : I → FreeSemigroup A × FreeSemigroup A) :
    FreeSemigroup A → FreeSemigroup A → Prop :=
  fun x y ↦ ∃ i, R i = (x, y)

/-- The free semigroup modulo the smallest congruence containing its defining pairs. -/
abbrev PresentedSemigroup {A : Type u} {I : Type v}
    (R : I → FreeSemigroup A × FreeSemigroup A) :=
  (conGen (definingRelations R)).Quotient

/-- A presentation is finite when its generator and relation index types are finite. -/
def FinitePresentation (A : Type u) (I : Type v) : Prop := Finite A ∧ Finite I

/-- A semigroup is finitely presented when it is isomorphic to a finite presentation. -/
def FinitelyPresented (S : Type w) [Semigroup S] : Prop :=
  ∃ (n m : ℕ) (R : Fin m → FreeSemigroup (Fin n) × FreeSemigroup (Fin n)),
    Nonempty (PresentedSemigroup R ≃* S)

/-- The word problem is equality of the classes of two nonempty words. -/
def WordProblem {A : Type u} {I : Type v}
    (R : I → FreeSemigroup A × FreeSemigroup A) (x y : FreeSemigroup A) : Prop :=
  (conGen (definingRelations R)).toQuotient x =
    (conGen (definingRelations R)).toQuotient y

/-- A defining relation applied inside arbitrary, possibly empty, contexts. -/
def ContextStep {A : Type u} {I : Type v}
    (R : I → FreeSemigroup A × FreeSemigroup A) (x y : List A) : Prop :=
  ∃ (i : I) (p s : List A),
    x = p ++ (FreeSemigroup.toFreeMonoid (R i).1).toList ++ s ∧
    y = p ++ (FreeSemigroup.toFreeMonoid (R i).2).toList ++ s

/-- A quasi-identity has finitely many premises and a conclusion between nonempty words. -/
structure QuasiIdentity (X : Type u) where
  premiseCount : ℕ
  premises : Fin premiseCount → FreeSemigroup X × FreeSemigroup X
  left : FreeSemigroup X
  right : FreeSemigroup X

/-- An assignment satisfies the premise equations. -/
def Respects {X : Type u} (q : QuasiIdentity X) {S : Type w} [Semigroup S]
    (f : X → S) : Prop :=
  ∀ i, FreeSemigroup.lift f (q.premises i).1 =
    FreeSemigroup.lift f (q.premises i).2

/-- Universal validity of the quasi-identity in a semigroup. -/
def HoldsIn {X : Type u} (q : QuasiIdentity X) (S : Type w) [Semigroup S] : Prop :=
  ∀ f : X → S, Respects q f → FreeSemigroup.lift f q.left = FreeSemigroup.lift f q.right

/-- A yes-instance of the uniform word problem for a class of semigroups. -/
def UniformWordProblem {X : Type u} (q : QuasiIdentity X)
    (K : (S : Type w) → Semigroup S → Prop) : Prop :=
  ∀ (S : Type w) [s : Semigroup S], K S s → HoldsIn q S

/-- Closure of a class under taking subsemigroups. -/
def ClosedUnderSubsemigroups (K : (S : Type w) → Semigroup S → Prop) : Prop :=
  ∀ (S : Type w) [s : Semigroup S], K S s →
    ∀ T : Subsemigroup S, K T inferInstance

/-- Validity tested on assignments whose images generate the target semigroup. -/
def GeneratedWordProblem {X : Type u} (q : QuasiIdentity X)
    (K : (S : Type w) → Semigroup S → Prop) : Prop :=
  ∀ (S : Type w) [s : Semigroup S], K S s →
    ∀ f : X → S, Respects q f → Subsemigroup.closure (Set.range f) = ⊤ →
      FreeSemigroup.lift f q.left = FreeSemigroup.lift f q.right

/-- The monoid defining relation associated to a finite list of word pairs. -/
def monoidRelations {A : Type u}
    (R : List (Cslib.Decidability.Rewriting.Rule A)) :
    FreeMonoid A → FreeMonoid A → Prop :=
  fun x y ↦ ∃ r ∈ R, x = FreeMonoid.ofList r.1 ∧ y = FreeMonoid.ofList r.2

/-- The word problem of the monoid presented by a finite list of relations. -/
def MonoidWordProblem {A : Type u}
    (R : List (Cslib.Decidability.Rewriting.Rule A)) (x y : List A) : Prop :=
  PresentedMonoid.mk (monoidRelations R) (FreeMonoid.ofList x) =
    PresentedMonoid.mk (monoidRelations R) (FreeMonoid.ofList y)

/-- Semigroup presentations and their word problems: equality in the generated-congruence
quotient is finite contextual rewriting in either direction. Assignments respecting the defining
relations correspond uniquely to semigroup homomorphisms from the quotient. For a finite alphabet,
uniform quasi-identity validity is equivalently equality under all such homomorphisms; testing
generated members suffices for classes closed under subsemigroups. The word problem of a finite
monoid presentation is the Thue-system word problem, allowing empty words and contexts.

Sources: B. Poonen, *Undecidable problems: a sampler*, arXiv:1204.0299v2, §6.2;
M. Sapir, *Minsky Machines and Algorithmic Problems*, arXiv:1504.07736v1, §§3–5;
S. W. Margolis, J. C. Meakin and M. V. Sapir, *Algorithmic problems in groups, semigroups and
inverse semigroups* (1995), doi:10.1007/978-94-011-0149-3_6, §1.
-/
public theorem_wanted semigroupPresentationsWordProblem :
    (∀ (A : Type u) (I : Type v) (R : I → FreeSemigroup A × FreeSemigroup A)
      (x y : FreeSemigroup A),
      WordProblem R x y ↔ Relation.EqvGen (ContextStep R)
        (FreeSemigroup.toFreeMonoid x).toList (FreeSemigroup.toFreeMonoid y).toList) ∧
    (∀ (X : Type u) (q : QuasiIdentity X) (S : Type w) [Semigroup S]
      (f : X → S), Respects q f ↔
      ∃! h : PresentedSemigroup q.premises →ₙ* S,
        ∀ a, h ((conGen (definingRelations q.premises)).toQuotient (FreeSemigroup.of a)) =
          f a) ∧
    (∀ (X : Type u) [Finite X] (q : QuasiIdentity X)
      (K : (S : Type w) → Semigroup S → Prop),
      (UniformWordProblem q K ↔
        ∀ (S : Type w) [s : Semigroup S], K S s →
          ∀ h : PresentedSemigroup q.premises →ₙ* S,
            h ((conGen (definingRelations q.premises)).toQuotient q.left) =
              h ((conGen (definingRelations q.premises)).toQuotient q.right)) ∧
      (ClosedUnderSubsemigroups K →
        (UniformWordProblem q K ↔ GeneratedWordProblem q K))) ∧
    (∀ (A : Type u) [Finite A]
      (R : List (Cslib.Decidability.Rewriting.Rule A)) (x y : List A),
      MonoidWordProblem R x y ↔ Cslib.Decidability.Rewriting.ThueWP (R, x, y))

end MathlibExt.GroupTheory.SemigroupPresentationsWordProblemWanted
