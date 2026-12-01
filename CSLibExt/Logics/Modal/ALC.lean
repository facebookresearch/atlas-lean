/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Logics.Modal.Unary.Basic

/-!
# ALC description logic

Concepts are unary modal formulas, with one modality per role name. The
existing diamond and box give existential and universal role restriction.
An interpretation has a nonempty carrier, concept and role interpretations,
and a map interpreting individual names. Distinct names may denote the same individual.
The ABox syntax covers concept and role assertions, not individual equality or inequality.

See [*A Description Logic Primer*](https://arxiv.org/abs/1201.4089v1)
by Krötzsch, Simančík, and Horrocks, Sections 4–5 and Tables 1–2.
-/

@[expose] public section

namespace Cslib.Logic.Modal.ALC

universe u v w d

/-- ALC concepts, using the existing syntax for indexed unary modal logic. -/
abbrev Concept (ConceptName : Type u) (Role : Type v) :=
  Proposition (PFunctor.linear.{v, 0} Role) ConceptName

/-- An ALC interpretation is a nonempty unary modal model with named individuals. -/
structure Interpretation (ConceptName : Type u) (Role : Type v) (Individual : Type w) where
  /-- The interpretation domain. -/
  Domain : Type d
  /-- Every interpretation has a nonempty domain. -/
  nonempty_domain : Nonempty Domain
  /-- The predicate for each concept name and the binary relation for each role. -/
  modal : Model Domain (PFunctor.linear.{v, 0} Role) ConceptName
  /-- The denotation of each individual name. -/
  individual : Individual → Domain

/-- A concept inclusion `lhs ⊑ rhs`. -/
structure Inclusion (ConceptName : Type u) (Role : Type v) where
  /-- The concept on the left of the inclusion. -/
  lhs : Concept ConceptName Role
  /-- The concept on the right of the inclusion. -/
  rhs : Concept ConceptName Role

/-- ABox assertions state that a concept holds or that a role relates two named individuals. -/
inductive Assertion (ConceptName : Type u) (Role : Type v) (Individual : Type w) where
  | concept (C : Concept ConceptName Role) (a : Individual)
  | role (r : Role) (a b : Individual)

/-- A finite collection of concept inclusions; order and repetition do not affect semantics. -/
abbrev TBox (ConceptName : Type u) (Role : Type v) := List (Inclusion ConceptName Role)

/-- A finite collection of individual assertions; order and repetition do not affect semantics. -/
abbrev ABox (ConceptName : Type u) (Role : Type v) (Individual : Type w) :=
  List (Assertion ConceptName Role Individual)

variable {ConceptName : Type u} {Role : Type v} {Individual : Type w}

/-- An interpretation satisfies an assertion when it holds of the denoted individuals. -/
def Assertion.Holds (α : Assertion ConceptName Role Individual)
    (I : Interpretation.{u, v, w, d} ConceptName Role Individual) : Prop :=
  match α with
  | .concept C a => Satisfies I.modal (I.individual a) C
  | .role r a b => I.modal.toFrame.diagonal r (I.individual a) (I.individual b)

/-- A TBox holds when each inclusion holds at every domain element, not only the named ones. -/
def Interpretation.ModelsTBox (I : Interpretation.{u, v, w, d} ConceptName Role Individual)
    (T : TBox ConceptName Role) : Prop :=
  ∀ g ∈ T, ∀ x, Satisfies I.modal x g.lhs → Satisfies I.modal x g.rhs

/-- An ABox holds when every assertion holds under the same interpretation. -/
def Interpretation.ModelsABox (I : Interpretation.{u, v, w, d} ConceptName Role Individual)
    (A : ABox ConceptName Role Individual) : Prop :=
  ∀ α ∈ A, α.Holds I

/-- A concept is satisfiable relative to a TBox if some element of a model realizes it.
The universe `d` specifies the allowed domain types. -/
def ConceptSatisfiable (T : TBox ConceptName Role) (C : Concept ConceptName Role) : Prop :=
  ∃ I : Interpretation.{u, v, w, d} ConceptName Role Individual,
    I.ModelsTBox T ∧ ∃ x, Satisfies I.modal x C

/-- `C` is subsumed by `D` relative to `T` if their inclusion holds in every model of `T`. -/
def Subsumes (T : TBox ConceptName Role) (C D : Concept ConceptName Role) : Prop :=
  ∀ I : Interpretation.{u, v, w, d} ConceptName Role Individual,
    I.ModelsTBox T → ∀ x, Satisfies I.modal x C → Satisfies I.modal x D

/-- An ABox is consistent relative to a TBox if they have a common model. -/
def Consistent (T : TBox ConceptName Role) (A : ABox ConceptName Role Individual) : Prop :=
  ∃ I : Interpretation.{u, v, w, d} ConceptName Role Individual,
    I.ModelsTBox T ∧ I.ModelsABox A

/-- An assertion is entailed if it holds in every common model of the TBox and ABox. -/
def Entails (T : TBox ConceptName Role) (A : ABox ConceptName Role Individual)
    (α : Assertion ConceptName Role Individual) : Prop :=
  ∀ I : Interpretation.{u, v, w, d} ConceptName Role Individual,
    I.ModelsTBox T → I.ModelsABox A → α.Holds I

/-- Subsumption reduces to unsatisfiability of `C ⊓ ¬D` under the same TBox. -/
theorem subsumes_iff_not_satisfiable (T : TBox ConceptName Role) (C D : Concept ConceptName Role) :
    Subsumes.{u, v, w, d} (Individual := Individual) T C D ↔
      ¬ ConceptSatisfiable.{u, v, w, d} (Individual := Individual) T (C.and D.not) := by
  classical
  constructor
  · intro h ⟨I, hT, x, hx⟩
    obtain ⟨hC, hnD⟩ := Satisfies.and_iff_and.mp hx
    exact Satisfies.not_iff_not.mp hnD (h I hT x hC)
  · intro h I hT x hC
    by_contra hnD
    exact h ⟨I, hT, x, Satisfies.and_iff_and.mpr ⟨hC, Satisfies.not_iff_not.mpr hnD⟩⟩

end Cslib.Logic.Modal.ALC
