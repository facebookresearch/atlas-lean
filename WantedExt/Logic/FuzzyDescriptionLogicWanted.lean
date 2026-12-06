/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.Modal.ALC
public import Mathlib.Topology.UnitInterval
public import Mathlib.Order.GaloisConnection.Defs

@[expose] public section

namespace WantedExt.Logic.FuzzyDescriptionLogicWanted

open Cslib.Logic.Modal

universe u v w d

/-- The ALE fragment of the existing ALC syntax. Derived classical connectives are used
only as syntax constructors; their Boolean satisfaction relation is not used. -/
inductive IsALE (ConceptName : Type u) (Role : Type v) : ALC.Concept ConceptName Role → Prop
  | atom (a : ConceptName) : IsALE ConceptName Role (.atom a)
  | bot : IsALE ConceptName Role .false
  | top : IsALE ConceptName Role .true
  | conjunction {C D} : IsALE ConceptName Role C → IsALE ConceptName Role D →
      IsALE ConceptName Role (C.and D)
  | implication {C D} : IsALE ConceptName Role C → IsALE ConceptName Role D →
      IsALE ConceptName Role (C.imp D)
  | existential (r : Role) {C} : IsALE ConceptName Role C →
      IsALE ConceptName Role (.triangle r (fun _ => C))
  | universal (r : Role) {C} : IsALE ConceptName Role C →
      IsALE ConceptName Role (.nabla r (fun _ => C))

/-- A continuous t-norm on the real unit interval. -/
structure ContinuousTNorm where
  tensor : unitInterval → unitInterval → unitInterval
  associative : ∀ x y z, tensor (tensor x y) z = tensor x (tensor y z)
  commutative : ∀ x y, tensor x y = tensor y x
  monotone : ∀ x x' y y', x ≤ x' → y ≤ y' → tensor x y ≤ tensor x' y'
  unit : ∀ x, tensor x 1 = x
  continuous : Continuous (Function.uncurry tensor)

/-- A rational truth degree between zero and one. -/
abbrev Grade := {q : ℚ // 0 ≤ q ∧ q ≤ 1}

inductive Comparison
  | atLeast
  | equal

/-- Fuzzy valuations on the domain and individual map of an existing ALC interpretation.
Its classical modal component has no role in fuzzy evaluation. -/
structure FuzzyInterpretation (ConceptName : Type u) (Role : Type v) (Individual : Type w) where
  base : ALC.Interpretation.{u, v, w, d} ConceptName Role Individual
  conceptName : ConceptName → base.Domain → unitInterval
  role : Role → base.Domain → base.Domain → unitInterval

structure GradedAssertion (ConceptName : Type u) (Role : Type v) (Individual : Type w) where
  assertion : ALC.Assertion ConceptName Role Individual
  wellFormed : match assertion with
    | .concept C _ => IsALE ConceptName Role C
    | .role _ _ _ => True
  comparison : Comparison
  grade : Grade

structure GradedInclusion (ConceptName : Type u) (Role : Type v) where
  inclusion : ALC.Inclusion ConceptName Role
  lhs_wellFormed : IsALE ConceptName Role inclusion.lhs
  rhs_wellFormed : IsALE ConceptName Role inclusion.rhs
  grade : Grade

/-- Lists represent finite sets: order and repetition do not affect satisfaction. -/
structure Ontology (ConceptName : Type u) (Role : Type v) (Individual : Type w) where
  abox : List (GradedAssertion ConceptName Role Individual)
  tbox : List (GradedInclusion ConceptName Role)

/-- Residuated evaluation of the ALE fragment, without imposing Boolean equations on
negation or disjunction outside that fragment. -/
structure Semantics (ConceptName : Type u) (Role : Type v) (Individual : Type w)
    (t : ContinuousTNorm) where
  residuum : unitInterval → unitInterval → unitInterval
  residuation : ∀ x, GaloisConnection (t.tensor x) (residuum x)
  residuum_unique : ∀ f : unitInterval → unitInterval → unitInterval,
    (∀ x, GaloisConnection (t.tensor x) (f x)) → f = residuum
  value : (I : FuzzyInterpretation.{u, v, w, d} ConceptName Role Individual) →
    ALC.Concept ConceptName Role → I.base.Domain → unitInterval
  atom_eq : ∀ I a x, value I (.atom a) x = I.conceptName a x
  bot_eq : ∀ I x, value I .false x = 0
  top_eq : ∀ I x, value I .true x = 1
  conjunction_eq : ∀ I C D, IsALE ConceptName Role C → IsALE ConceptName Role D →
    ∀ x, value I (C.and D) x = t.tensor (value I C x) (value I D x)
  implication_eq : ∀ I C D, IsALE ConceptName Role C → IsALE ConceptName Role D →
    ∀ x, value I (C.imp D) x = residuum (value I C x) (value I D x)
  existential_eq : ∀ I r C, IsALE ConceptName Role C → ∀ x,
    value I (.triangle r (fun _ => C)) x = ⨆ y, t.tensor (I.role r x y) (value I C y)
  universal_eq : ∀ I r C, IsALE ConceptName Role C → ∀ x,
    value I (.nabla r (fun _ => C)) x = ⨅ y, residuum (I.role r x y) (value I C y)

def Comparison.Holds (comparison : Comparison) (grade : Grade) (value : unitInterval) : Prop :=
  match comparison with
  | .atLeast => (grade.val : ℝ) ≤ (value : ℝ)
  | .equal => (value : ℝ) = (grade.val : ℝ)

def Models {ConceptName : Type u} {Role : Type v} {Individual : Type w}
    {t : ContinuousTNorm} (s : Semantics.{u, v, w, d} ConceptName Role Individual t)
    (I : FuzzyInterpretation.{u, v, w, d} ConceptName Role Individual)
    (O : Ontology ConceptName Role Individual) : Prop :=
  (∀ a ∈ O.abox, a.comparison.Holds a.grade (match a.assertion with
    | .concept C i => s.value I C (I.base.individual i)
    | .role r i j => I.role r (I.base.individual i) (I.base.individual j))) ∧
  (∀ g ∈ O.tbox, (g.grade.val : ℝ) ≤
    ((⨅ x, s.residuum (s.value I g.inclusion.lhs x)
      (s.value I g.inclusion.rhs x) : unitInterval) : ℝ))

def WeaklyWitnessed {ConceptName : Type u} {Role : Type v} {Individual : Type w}
    {t : ContinuousTNorm} (s : Semantics.{u, v, w, d} ConceptName Role Individual t)
    (I : FuzzyInterpretation.{u, v, w, d} ConceptName Role Individual) : Prop :=
  ∀ r C, IsALE ConceptName Role C → ∀ x, ∃ y,
    s.value I (.triangle r (fun _ => C)) x = t.tensor (I.role r x y) (s.value I C y)

def Witnessed {ConceptName : Type u} {Role : Type v} {Individual : Type w}
    {t : ContinuousTNorm} (s : Semantics.{u, v, w, d} ConceptName Role Individual t)
    (I : FuzzyInterpretation.{u, v, w, d} ConceptName Role Individual) : Prop :=
  WeaklyWitnessed s I ∧ ∀ r C, IsALE ConceptName Role C → ∀ x, ∃ y,
    s.value I (.nabla r (fun _ => C)) x = s.residuum (I.role r x y) (s.value I C y)

def QuasiWitnessed {ConceptName : Type u} {Role : Type v} {Individual : Type w}
    {t : ContinuousTNorm} (s : Semantics.{u, v, w, d} ConceptName Role Individual t)
    (I : FuzzyInterpretation.{u, v, w, d} ConceptName Role Individual) : Prop :=
  WeaklyWitnessed s I ∧ ∀ r C, IsALE ConceptName Role C → ∀ x,
    s.value I (.nabla r (fun _ => C)) x ≠ 0 → ∃ y,
      s.value I (.nabla r (fun _ => C)) x = s.residuum (I.role r x y) (s.value I C y)

def StronglyWitnessed {ConceptName : Type u} {Role : Type v} {Individual : Type w}
    {t : ContinuousTNorm} (s : Semantics.{u, v, w, d} ConceptName Role Individual t)
    (I : FuzzyInterpretation.{u, v, w, d} ConceptName Role Individual) : Prop :=
  Witnessed s I ∧ ∀ C D, IsALE ConceptName Role C → IsALE ConceptName Role D → ∃ y,
    (⨅ x, s.residuum (s.value I C x) (s.value I D x)) =
      s.residuum (s.value I C y) (s.value I D y)

inductive ModelClass
  | all
  | weaklyWitnessed
  | witnessed
  | quasiWitnessed
  | stronglyWitnessed
  | finite

def ModelClass.Holds {ConceptName : Type u} {Role : Type v} {Individual : Type w}
    {t : ContinuousTNorm} (kind : ModelClass)
    (s : Semantics.{u, v, w, d} ConceptName Role Individual t)
    (I : FuzzyInterpretation.{u, v, w, d} ConceptName Role Individual) : Prop :=
  match kind with
  | .all => True
  | .weaklyWitnessed => WeaklyWitnessed s I
  | .witnessed => Witnessed s I
  | .quasiWitnessed => QuasiWitnessed s I
  | .stronglyWitnessed => StronglyWitnessed s I
  | .finite => Finite I.base.Domain

def Consistent {ConceptName : Type u} {Role : Type v} {Individual : Type w}
    {t : ContinuousTNorm} (s : Semantics.{u, v, w, d} ConceptName Role Individual t)
    (O : Ontology ConceptName Role Individual) (kind : ModelClass := .all) : Prop :=
  ∃ I : FuzzyInterpretation.{u, v, w, d} ConceptName Role Individual,
    Models s I O ∧ kind.Holds s I

/-- The fuzzy description logic `*`-ALE: every continuous t-norm has its unique residuum
and a unit-interval valuation obeying the concept equations. `Ontology`, `Models`, and
`Consistent` give finite graded ontologies and consistency for all, weakly witnessed,
witnessed, quasi-witnessed, strongly witnessed, and finite models. Strong witnessing
ranges over every pair of ALE concepts, including those absent from the ontology.
The ALC prerequisite is reused as syntax and as a nonempty domain with individual names;
its Boolean satisfaction relation does not interpret the fuzzy connectives.

Source: F. Baader and R. Peñaloza, “On the undecidability of fuzzy description logics
with GCIs and product t-norm”, FroCoS 2011, pp. 55–70, Sections 2–3,
https://doi.org/10.1007/978-3-642-24364-6_5. The ordinal-sum and product-starting remarks
provide context for this definition rather than additional claims of this declaration. -/
public def_wanted fuzzyALE (ConceptName : Type u) (Role : Type v) (Individual : Type w)
    (t : ContinuousTNorm) : Semantics.{u, v, w, d} ConceptName Role Individual t

end WantedExt.Logic.FuzzyDescriptionLogicWanted
