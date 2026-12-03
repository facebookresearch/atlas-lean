/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Set.Basic

public section

universe u v w d

namespace ALC

/-- ALC concepts over arbitrary types of concept names and role names. -/
inductive Concept (ConceptName : Type u) (RoleName : Type v) where
  | atomic : ConceptName → Concept ConceptName RoleName
  | top : Concept ConceptName RoleName
  | bottom : Concept ConceptName RoleName
  | neg : Concept ConceptName RoleName → Concept ConceptName RoleName
  | conj : Concept ConceptName RoleName → Concept ConceptName RoleName →
      Concept ConceptName RoleName
  | disj : Concept ConceptName RoleName → Concept ConceptName RoleName →
      Concept ConceptName RoleName
  | existsRole : RoleName → Concept ConceptName RoleName → Concept ConceptName RoleName
  | forallRole : RoleName → Concept ConceptName RoleName → Concept ConceptName RoleName

/-- An interpretation with its own nonempty domain; individual names need not be distinct. -/
structure Interpretation (ConceptName : Type u) (RoleName : Type v)
    (IndividualName : Type w) where
  Domain : Type d
  domain_nonempty : Nonempty Domain
  concept : ConceptName → Set Domain
  role : RoleName → Domain → Domain → Prop
  individual : IndividualName → Domain

/-- The extension of a concept in an interpretation. -/
def Concept.denote {ConceptName : Type u} {RoleName : Type v} {IndividualName : Type w}
    (I : Interpretation.{u, v, w, d} ConceptName RoleName IndividualName) :
    Concept ConceptName RoleName → Set I.Domain
  | .atomic A => I.concept A
  | .top => Set.univ
  | .bottom => ∅
  | .neg C => (C.denote I)ᶜ
  | .conj C D => C.denote I ∩ D.denote I
  | .disj C D => C.denote I ∪ D.denote I
  | .existsRole r C => {x | ∃ y, I.role r x y ∧ y ∈ C.denote I}
  | .forallRole r C => {x | ∀ y, I.role r x y → y ∈ C.denote I}

/-- A finite set of concept inclusions. -/
abbrev TBox (ConceptName : Type u) (RoleName : Type v) :=
  Finset (Concept ConceptName RoleName × Concept ConceptName RoleName)

/-- Concept and role assertions about individual names. -/
inductive Assertion (ConceptName : Type u) (RoleName : Type v) (IndividualName : Type w) where
  | concept : Concept ConceptName RoleName → IndividualName →
      Assertion ConceptName RoleName IndividualName
  | role : RoleName → IndividualName → IndividualName →
      Assertion ConceptName RoleName IndividualName

/-- A finite set of assertions. -/
abbrev ABox (ConceptName : Type u) (RoleName : Type v) (IndividualName : Type w) :=
  Finset (Assertion ConceptName RoleName IndividualName)

/-- A TBox holds when each inclusion holds in the interpretation. -/
def Interpretation.modelsTBox {ConceptName : Type u} {RoleName : Type v}
    {IndividualName : Type w}
    (I : Interpretation.{u, v, w, d} ConceptName RoleName IndividualName)
    (T : TBox ConceptName RoleName) : Prop :=
  ∀ inclusion ∈ T, inclusion.1.denote I ⊆ inclusion.2.denote I

/-- Truth of an assertion, evaluated at the denotations of its individual names. -/
def Assertion.holds {ConceptName : Type u} {RoleName : Type v} {IndividualName : Type w}
    (I : Interpretation.{u, v, w, d} ConceptName RoleName IndividualName) :
    Assertion ConceptName RoleName IndividualName → Prop
  | .concept C a => I.individual a ∈ C.denote I
  | .role r a b => I.role r (I.individual a) (I.individual b)

/-- An ABox holds when every assertion in it holds. -/
def Interpretation.modelsABox {ConceptName : Type u} {RoleName : Type v}
    {IndividualName : Type w}
    (I : Interpretation.{u, v, w, d} ConceptName RoleName IndividualName)
    (A : ABox ConceptName RoleName IndividualName) : Prop :=
  ∀ assertion ∈ A, assertion.holds I

/-- Some model of the TBox gives the concept a nonempty extension. -/
def Satisfiable {ConceptName : Type u} {RoleName : Type v} (IndividualName : Type w)
    (T : TBox ConceptName RoleName) (C : Concept ConceptName RoleName) : Prop :=
  ∃ I : Interpretation.{u, v, w, d} ConceptName RoleName IndividualName,
    I.modelsTBox T ∧ (C.denote I).Nonempty

/-- Every model of the TBox interprets the first concept as a subset of the second. -/
def SubsumedBy {ConceptName : Type u} {RoleName : Type v} (IndividualName : Type w)
    (T : TBox ConceptName RoleName) (C D : Concept ConceptName RoleName) : Prop :=
  ∀ I : Interpretation.{u, v, w, d} ConceptName RoleName IndividualName,
    I.modelsTBox T → C.denote I ⊆ D.denote I

/-- Some interpretation satisfies both the TBox and the ABox. -/
def Consistent {ConceptName : Type u} {RoleName : Type v} {IndividualName : Type w}
    (T : TBox ConceptName RoleName) (A : ABox ConceptName RoleName IndividualName) : Prop :=
  ∃ I : Interpretation.{u, v, w, d} ConceptName RoleName IndividualName,
    I.modelsTBox T ∧ I.modelsABox A

/-- Every interpretation satisfying both boxes satisfies the assertion. -/
def Entails {ConceptName : Type u} {RoleName : Type v} {IndividualName : Type w}
    (T : TBox ConceptName RoleName) (A : ABox ConceptName RoleName IndividualName)
    (assertion : Assertion ConceptName RoleName IndividualName) : Prop :=
  ∀ I : Interpretation.{u, v, w, d} ConceptName RoleName IndividualName,
    I.modelsTBox T → I.modelsABox A → assertion.holds I

/--
For ALC, a concept is subsumed by another with respect to a TBox if and only if
its conjunction with the negation of the other concept is unsatisfiable with
respect to the same TBox.

Interpretations range over all nonempty domains in the arbitrary universe `d`.
No finiteness of domains or name types, or unique-name assumption, is imposed.
Universal restrictions are vacuous at elements without relevant successors.
The equivalence also includes inconsistent TBoxes.

Source: M. Krötzsch, F. Simančík and I. Horrocks, *A description logic primer*,
arXiv:1201.4089 (2012), https://arxiv.org/abs/1201.4089.
-/
theorem_wanted subsumedBy_iff_not_satisfiable_conj_neg
    (ConceptName : Type u) (RoleName : Type v) (IndividualName : Type w)
    (T : TBox ConceptName RoleName) (C D : Concept ConceptName RoleName) :
    SubsumedBy.{u, v, w, d} IndividualName T C D ↔
      ¬ Satisfiable.{u, v, w, d} IndividualName T (.conj C (.neg D))

end ALC
