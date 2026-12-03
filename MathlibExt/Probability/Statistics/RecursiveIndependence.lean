/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.Conditional
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Logic.Relation

/-!
# Conditional relevance and the marginal dependence graph

For a finite family of observations (including a distinguished response), an observation
is relevant if it is dependent on the response in at least one context of other observations.
The edges used by recursive independence testing, in contrast, are *marginal* dependencies.
Coordinate spaces may differ; in particular the response can be binary and the predictors real.

Reference: R. Nilsson, J. M. Peña, J. Björkegren and J. Tegnér, *Detecting multivariate
differentially expressed genes*, BMC Bioinformatics 8 (2007), 150, Eq. (2) and Supplement 1,
Definition 1.
-/

@[expose] public section

namespace MathlibExt.Probability.RecursiveIndependence

open MeasureTheory ProbabilityTheory

variable {V : Type*} {E : V → Type*} [∀ i, MeasurableSpace (E i)]

/-- Projection of the joint observation onto the coordinates of `S`. -/
def block (S : Finset V) (x : ∀ i, E i) : ∀ i : S, E i := fun i => x i

theorem measurable_block (S : Finset V) : Measurable (block (E := E) S) :=
  Measurable.of_eval fun i => measurable_pi_apply i.val

variable [Fintype V] [DecidableEq V] [∀ i, StandardBorelSpace (E i)]

/-- Block independence given the observations on `S`. With an empty context this is ordinary
independence; with a nonempty context it is conditional independence given the sigma-algebra
of the observed block, not independence in one arbitrarily chosen stratum. -/
def BlockCI (μ : Measure (∀ i, E i)) [IsProbabilityMeasure μ] (A B S : Finset V) : Prop :=
  if S = ∅ then IndepFun (block A) (block B) μ else
    CondIndepFun (.comap (block S) inferInstance) (measurable_block S).comap_le
      (block A) (block B) μ

/-- The two extra independence laws in the PCWT class. The extra variable in weak
transitivity is a *single* variable outside all three blocks. -/
structure IsCWT (μ : Measure (∀ i, E i)) [IsProbabilityMeasure μ] : Prop where
  /-- Composition on disjoint blocks. -/
  composition : ∀ A B C S : Finset V, Disjoint A B → Disjoint A C → Disjoint A S →
    Disjoint B C → Disjoint B S → Disjoint C S → BlockCI μ A B S → BlockCI μ A C S →
    BlockCI μ A (B ∪ C) S
  /-- Weak transitivity on disjoint blocks. -/
  weakTransitivity : ∀ (A B S : Finset V) (k : V), Disjoint A B → Disjoint A S →
    Disjoint B S → k ∉ A → k ∉ B → k ∉ S → BlockCI μ A B S → BlockCI μ A B (insert k S) →
    BlockCI μ A {k} S ∨ BlockCI μ {k} B S

/-- Strict positivity relative to the stated coordinate reference measures, plus composition
and weak transitivity. Mutual absolute continuity expresses a positive density up to null
sets; with counting references on finite state spaces it requires every cell to be positive. -/
def IsPCWT (μ : Measure (∀ i, E i)) [IsProbabilityMeasure μ] (ν : ∀ i, Measure (E i))
    [∀ i, SigmaFinite (ν i)] : Prop :=
  μ ≪ Measure.pi ν ∧ Measure.pi ν ≪ μ ∧ IsCWT μ

/-- A predictor distinct from the response is relevant if *some* context, containing neither
endpoint, exhibits conditional dependence. The empty context is allowed. -/
def Relevant (μ : Measure (∀ i, E i)) [IsProbabilityMeasure μ] (y k : V) : Prop :=
  k ≠ y ∧ ∃ S : Finset V, y ∉ S ∧ k ∉ S ∧ ¬ BlockCI μ {y} {k} S

/-- A loopless marginal dependence edge; no other observations are conditioned on. -/
def MarginalEdge (μ : Measure (∀ i, E i)) [IsProbabilityMeasure μ] (y k : V) : Prop :=
  k ≠ y ∧ ¬ BlockCI μ {y} {k} ∅

/-- A direct marginal dependence is already a witness of multivariate relevance. The converse
need not hold: an observation may become informative only after conditioning. -/
theorem MarginalEdge.relevant {μ : Measure (∀ i, E i)} [IsProbabilityMeasure μ] {y k : V}
    (h : MarginalEdge μ y k) : Relevant μ y k :=
  ⟨h.1, ∅, Finset.notMem_empty _, Finset.notMem_empty _, h.2⟩

/-- If the destination is outside the response component, then every candidate predecessor
is either outside that component or marginally independent of the destination. This is the
one-way composite null used in Supplement 1, Theorem 4: it need not be an equivalence for
an incomplete frontier. -/
theorem not_reachable_route_null {μ : Measure (∀ i, E i)} [IsProbabilityMeasure μ]
    {y i j : V} (h : ¬ Relation.ReflTransGen (MarginalEdge μ) y j) (hne : j ≠ i) :
    ¬ Relation.ReflTransGen (MarginalEdge μ) y i ∨ BlockCI μ {i} {j} ∅ := by
  by_cases hi : Relation.ReflTransGen (MarginalEdge μ) y i
  · right
    by_contra hc
    exact h (hi.tail ⟨hne, hc⟩)
  · exact Or.inl hi

/-- Marginal dependence edges can be traversed in either direction. -/
theorem marginalEdge_comm (μ : Measure (∀ i, E i)) [IsProbabilityMeasure μ] (i j : V) :
    MarginalEdge μ i j ↔ MarginalEdge μ j i := by
  simp only [MarginalEdge, BlockCI, ite_true]
  exact and_congr ne_comm (not_congr ⟨IndepFun.symm, IndepFun.symm⟩)

end MathlibExt.Probability.RecursiveIndependence
