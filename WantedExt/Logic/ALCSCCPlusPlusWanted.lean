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

/-- Set terms of quantifier-free Boolean algebra with Presburger arithmetic (QFBAPA): set
variables, the empty set `∅`, the universe `U`, and closure under intersection `∩`, union `∪`
and complement. -/
inductive SetTerm (Var : Type) where
  | var (v : Var)
  | empty
  | univ
  | inter (s t : SetTerm Var)
  | union (s t : SetTerm Var)
  | compl (s : SetTerm Var)

/-- Presburger terms of QFBAPA: integer constants `k`, cardinalities `|s|` of set terms `s`,
sums `k + l` of Presburger terms, and products `n · k` of a Presburger term by an integer
constant `n`. -/
inductive IntegerTerm (Var : Type) where
  | constant (k : Int)
  | card (s : SetTerm Var)
  | add (k l : IntegerTerm Var)
  | scale (n : Int) (k : IntegerTerm Var)

/-- Atomic QFBAPA constraints: `s = t` and `s ⊆ t` for set terms `s`, `t`, and `k = l`, `k < l`
and `n ∣ k` for Presburger terms `k`, `l` and an integer constant `n`. -/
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

/-- The set a set term denotes under an assignment `σ` of sets to its variables: each variable
`v` denotes `σ v`, `∅` the empty set, `U` the whole domain, and `∩`, `∪` and complement are taken
in the domain. -/
def SetTerm.eval {Var Domain : Type} (σ : Var → Set Domain) : SetTerm Var → Set Domain
  | .var v => σ v
  | .empty => ∅
  | .univ => Set.univ
  | .inter s t => s.eval σ ∩ t.eval σ
  | .union s t => s.eval σ ∪ t.eval σ
  | .compl s => (s.eval σ)ᶜ

/-- The integer a Presburger term denotes under an assignment `σ` of sets of a finite domain to
its variables: a constant `k` denotes `k`, `|s|` the number of elements of the set `s` denotes,
and sums and products by constants are computed in the integers. -/
noncomputable def IntegerTerm.eval {Var Domain : Type} [Finite Domain]
    (σ : Var → Set Domain) : IntegerTerm Var → Int
  | .constant k => k
  | .card s => (s.eval σ).ncard
  | .add k l => k.eval σ + l.eval σ
  | .scale n k => n * k.eval σ

/-- Satisfaction of an atomic QFBAPA constraint under an assignment `σ` of sets of a finite
domain: `s = t` and `s ⊆ t` hold when the sets `s` and `t` denote are equal or included, and
`k = l`, `k < l` and `n ∣ k` hold when the integers `k` and `l` denote satisfy them. -/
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

/-- Role terms: a role name `r`, and, when inverse roles are enabled, its inverse `r⁻`. -/
inductive RoleTerm (RoleName : Type) (inverseRoles : Bool) where
  | forward (r : RoleName)
  | inverse (r : RoleName) (enabled : inverseRoles = true)

/-- Extended concepts: every ALC concept, the conjunction `C ⊓ D`, disjunction `C ⊔ D` and
negation `¬C` of extended concepts, and `sat(φ)` for a QFBAPA formula `φ` whose set variables are
role terms and extended concepts. Constraint variables contain only proper subconcepts,
so the inductive syntax admits no cyclic concept definitions. -/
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

/-- A semantics of extended concepts over finite interpretations: an extension of each extended
concept in each finite interpretation such that an ALC concept denotes its ALC extension,
`C ⊓ D`, `C ⊔ D` and `¬C` denote the intersection, union and complement of the extensions, and
`sat(φ)` denotes the elements `d` at which `φ` holds when each role term denotes the set of
role successors of `d` and each extended concept denotes its extension. -/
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

/-- Conjunctive-query atoms over variables: role atoms `r(x, y)` for a role term `r`, and concept
atoms `C(z)` for an extended concept `C`. -/
inductive QueryAtom (ConceptName RoleName Var : Type) (inverseRoles : Bool) where
  | role (r : RoleTerm RoleName inverseRoles) (x y : Var)
  | concept (C : ExtendedConcept ConceptName RoleName inverseRoles) (z : Var)

/-- A conjunctive query: a finite list of query atoms; ordering and duplicate atoms do not
affect satisfaction. -/
abbrev ConjunctiveQuery (ConceptName RoleName Var : Type) (inverseRoles : Bool) :=
  List (QueryAtom ConceptName RoleName Var inverseRoles)

/-- Satisfaction of a query atom under an assignment `ρ` of domain elements to variables:
`r(x, y)` holds when `ρ y` is an `r`-successor of `ρ x`, and `C(z)` holds when `ρ z` is in the
extension of `C`. -/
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
Baader, Bednarczyk and Rudolph build concepts from concept names with `⊓`, `⊔`, `¬` and `sat(c)`
for a single set or cardinality constraint `c`; this syntax also admits every ALC concept and
Boolean combinations of constraints inside `sat`.

Source: Baader, Bednarczyk and Rudolph, "Satisfiability and query answering in description
logics with global and local cardinality constraints", ECAI 2020,
doi:10.3233/FAIA200146, [arXiv:2002.06072v1](https://arxiv.org/abs/2002.06072v1),
Sections 2, 5 and 6. -/
def_wanted semantics (ConceptName RoleName : Type) [Finite ConceptName] [Finite RoleName]
    (inverseRoles : Bool) : Semantics ConceptName RoleName inverseRoles

end Cslib.Logic.Modal.ALCSCCPlusPlusWanted
