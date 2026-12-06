/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.Modal.ALC
public import Mathlib.Data.Set.Card

@[expose] public section

namespace Cslib.Logic.Modal.ALCSCCPlusPlusWanted

/-- Set terms of quantifier-free Boolean algebra with Presburger arithmetic. -/
inductive SetTerm (Var : Type) where
  | var (v : Var)
  | empty
  | univ
  | inter (s t : SetTerm Var)
  | union (s t : SetTerm Var)
  | compl (s : SetTerm Var)

/-- Presburger terms allow signed constants and multiplication only by constants. -/
inductive IntegerTerm (Var : Type) where
  | constant (k : Int)
  | card (s : SetTerm Var)
  | add (k l : IntegerTerm Var)
  | scale (n : Int) (k : IntegerTerm Var)

/-- Atomic set and cardinality constraints. -/
inductive Constraint (Var : Type) where
  | setEq (s t : SetTerm Var)
  | subset (s t : SetTerm Var)
  | intEq (k l : IntegerTerm Var)
  | lt (k l : IntegerTerm Var)
  | divides (n : Int) (k : IntegerTerm Var)

/-- Boolean combinations of QFBAPA constraints. -/
inductive Formula (Var : Type) where
  | atom (c : Constraint Var)
  | and (p q : Formula Var)
  | or (p q : Formula Var)
  | not (p : Formula Var)

/-- The universe and complements are relative to the substitution's ambient domain. -/
def SetTerm.eval {Var Domain : Type} (σ : Var → Set Domain) : SetTerm Var → Set Domain
  | .var v => σ v
  | .empty => ∅
  | .univ => Set.univ
  | .inter s t => s.eval σ ∩ t.eval σ
  | .union s t => s.eval σ ∪ t.eval σ
  | .compl s => (s.eval σ)ᶜ

/-- Cardinalities are coerced to signed integers; the ambient domain is finite. -/
noncomputable def IntegerTerm.eval {Var Domain : Type} [Finite Domain]
    (σ : Var → Set Domain) : IntegerTerm Var → Int
  | .constant k => k
  | .card s => (s.eval σ).ncard
  | .add k l => k.eval σ + l.eval σ
  | .scale n k => n * k.eval σ

/-- QFBAPA atomic satisfaction on finite sets. -/
def Constraint.Holds {Var Domain : Type} [Finite Domain]
    (σ : Var → Set Domain) : Constraint Var → Prop
  | .setEq s t => s.eval σ = t.eval σ
  | .subset s t => s.eval σ ⊆ t.eval σ
  | .intEq k l => k.eval σ = l.eval σ
  | .lt k l => k.eval σ < l.eval σ
  | .divides n k => n ∣ k.eval σ

/-- QFBAPA formulas use the ordinary Boolean operations on propositions. -/
def Formula.Holds {Var Domain : Type} [Finite Domain]
    (σ : Var → Set Domain) : Formula Var → Prop
  | .atom c => c.Holds σ
  | .and p q => p.Holds σ ∧ q.Holds σ
  | .or p q => p.Holds σ ∨ q.Holds σ
  | .not p => ¬ p.Holds σ

/-- Inverse-role syntax is available exactly when `inverseRoles = true`. -/
inductive RoleTerm (RoleName : Type) (inverseRoles : Bool) where
  | forward (r : RoleName)
  | inverse (r : RoleName) (enabled : inverseRoles = true)

/-- ALC is embedded unchanged. Constraint variables contain only proper subconcepts,
so the inductive syntax admits no cyclic concept definitions. Boolean constraint formulas
inside `sat` abbreviate Boolean combinations of atomic constraint expressions. -/
inductive ExtendedConcept (ConceptName RoleName : Type) (inverseRoles : Bool) where
  | alc (C : ALC.Concept ConceptName RoleName)
  | and (C D : ExtendedConcept ConceptName RoleName inverseRoles)
  | or (C D : ExtendedConcept ConceptName RoleName inverseRoles)
  | not (C : ExtendedConcept ConceptName RoleName inverseRoles)
  | sat (con : Formula
      (RoleTerm RoleName inverseRoles ⊕ ExtendedConcept ConceptName RoleName inverseRoles))

/-- Finite interpretations reuse the nonempty domain, model and individual denotations of ALC. -/
structure FiniteInterpretation (ConceptName RoleName Individual : Type) where
  base : ALC.Interpretation.{0, 0, 0, 0} ConceptName RoleName Individual
  finite_domain : Finite base.Domain

/-- Forward roles use the existing relation; inverse roles reverse its arguments. -/
def RoleTerm.Holds {ConceptName RoleName Individual : Type} {inverseRoles : Bool}
    (I : FiniteInterpretation ConceptName RoleName Individual) :
    RoleTerm RoleName inverseRoles → I.base.Domain → I.base.Domain → Prop
  | .forward r, d, e => I.base.modal.toFrame.diagonal r d e
  | .inverse r _, d, e => I.base.modal.toFrame.diagonal r e d

/-- An element's local role extension consists of its successors. -/
def RoleTerm.successors {ConceptName RoleName Individual : Type} {inverseRoles : Bool}
    (I : FiniteInterpretation ConceptName RoleName Individual)
    (d : I.base.Domain) (r : RoleTerm RoleName inverseRoles) : Set I.base.Domain :=
  {e | r.Holds I d e}

/-- The required semantics of extended concepts over finite interpretations. -/
structure Semantics (ConceptName RoleName : Type) (inverseRoles : Bool) where
  extension : {Individual : Type} → (I : FiniteInterpretation ConceptName RoleName Individual) →
    ExtendedConcept ConceptName RoleName inverseRoles → Set I.base.Domain
  alc_extension : ∀ (Individual : Type) (I : FiniteInterpretation ConceptName RoleName Individual)
    (C : ALC.Concept ConceptName RoleName),
    extension I (.alc C) = {d | Satisfies I.base.modal d C}
  and_extension : ∀ (Individual : Type) (I : FiniteInterpretation ConceptName RoleName Individual)
    (C D : ExtendedConcept ConceptName RoleName inverseRoles),
    extension I (.and C D) = extension I C ∩ extension I D
  or_extension : ∀ (Individual : Type) (I : FiniteInterpretation ConceptName RoleName Individual)
    (C D : ExtendedConcept ConceptName RoleName inverseRoles),
    extension I (.or C D) = extension I C ∪ extension I D
  not_extension : ∀ (Individual : Type) (I : FiniteInterpretation ConceptName RoleName Individual)
    (C : ExtendedConcept ConceptName RoleName inverseRoles),
    extension I (.not C) = (extension I C)ᶜ
  sat_extension : ∀ (Individual : Type) (I : FiniteInterpretation ConceptName RoleName Individual)
    (con : Formula
      (RoleTerm RoleName inverseRoles ⊕ ExtendedConcept ConceptName RoleName inverseRoles)),
    extension I (.sat con) =
      {d | letI := I.finite_domain
           con.Holds (fun v => match v with
             | .inl r => r.successors I d
             | .inr C => extension I C)}

/-- The substitution uses whole concept extensions globally and role successors locally. -/
def Semantics.substitution {ConceptName RoleName Individual : Type} {inverseRoles : Bool}
    (S : Semantics ConceptName RoleName inverseRoles)
    (I : FiniteInterpretation ConceptName RoleName Individual) (d : I.base.Domain) :
    (RoleTerm RoleName inverseRoles ⊕ ExtendedConcept ConceptName RoleName inverseRoles) →
      Set I.base.Domain
  | .inl r => r.successors I d
  | .inr C => S.extension I C

/-- Satisfiability requires a realizing element in some finite, nonempty interpretation. -/
def Semantics.Satisfiable {ConceptName RoleName : Type} {inverseRoles : Bool}
    (S : Semantics ConceptName RoleName inverseRoles)
    (C : ExtendedConcept ConceptName RoleName inverseRoles) : Prop :=
  ∃ I : FiniteInterpretation ConceptName RoleName Empty, (S.extension I C).Nonempty

/-- Conjunctive-query atoms use variables, rather than named-individual assertions. -/
inductive QueryAtom (ConceptName RoleName Var : Type) (inverseRoles : Bool) where
  | role (r : RoleTerm RoleName inverseRoles) (x y : Var)
  | concept (C : ExtendedConcept ConceptName RoleName inverseRoles) (z : Var)

/-- A finite query; ordering and duplicate atoms do not affect satisfaction. -/
abbrev ConjunctiveQuery (ConceptName RoleName Var : Type) (inverseRoles : Bool) :=
  List (QueryAtom ConceptName RoleName Var inverseRoles)

/-- Every atom is evaluated under the same assignment. -/
def QueryAtom.Holds {ConceptName RoleName Individual Var : Type} {inverseRoles : Bool}
    (S : Semantics ConceptName RoleName inverseRoles)
    (I : FiniteInterpretation ConceptName RoleName Individual) (ρ : Var → I.base.Domain) :
    QueryAtom ConceptName RoleName Var inverseRoles → Prop
  | .role r x y => r.Holds I (ρ x) (ρ y)
  | .concept C z => ρ z ∈ S.extension I C

/-- Boolean conjunctive-query satisfaction existentially binds one shared assignment. -/
def Semantics.QueryHolds {ConceptName RoleName Individual Var : Type} {inverseRoles : Bool}
    (S : Semantics ConceptName RoleName inverseRoles)
    (I : FiniteInterpretation ConceptName RoleName Individual)
    (q : ConjunctiveQuery ConceptName RoleName Var inverseRoles) : Prop :=
  ∃ ρ : Var → I.base.Domain, ∀ a ∈ q, a.Holds S I ρ

/-- A knowledge base is supplied by its model predicate. Entailment quantifies over all
finite models, including their unnamed elements, and is therefore finite entailment. -/
def Semantics.FiniteEntails {ConceptName RoleName Individual Var : Type} {inverseRoles : Bool}
    (S : Semantics ConceptName RoleName inverseRoles)
    (modelsKB : FiniteInterpretation ConceptName RoleName Individual → Prop)
    (q : ConjunctiveQuery ConceptName RoleName Var inverseRoles) : Prop :=
  ∀ I : FiniteInterpretation ConceptName RoleName Individual, modelsKB I → S.QueryHolds I q

/-- The description logic ALCSCC++ (`inverseRoles = false`) and its inverse-role extension
ALCISCC++ (`inverseRoles = true`), over finite concept-name and role-name signatures.
The wanted data assign extensions obeying `Semantics`' equations: unchanged ALC semantics,
Boolean operations and QFBAPA constraints mixing whole concept extensions with local role
successors. Interpretations are finite and nonempty; `Satisfiable`, `QueryHolds` and
`FiniteEntails` give concept satisfiability, Boolean conjunctive queries and finite entailment.

Source: Baader, Bednarczyk and Rudolph, "Satisfiability and query answering in description
logics with global and local cardinality constraints", ECAI 2020,
doi:10.3233/FAIA200146, [arXiv:2002.06072v1](https://arxiv.org/abs/2002.06072v1),
Sections 2, 5 and 6. -/
def_wanted semantics (ConceptName RoleName : Type) [Finite ConceptName] [Finite RoleName]
    (inverseRoles : Bool) : Semantics ConceptName RoleName inverseRoles

end Cslib.Logic.Modal.ALCSCCPlusPlusWanted
