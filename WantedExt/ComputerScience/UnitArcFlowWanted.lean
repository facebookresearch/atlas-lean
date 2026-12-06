/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.Graph.StronglyConnectedComponents
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Sum

@[expose] public section

namespace Cslib.Algorithms.Lean.Graph.UnitArcFlow

open StronglyConnectedComponents

/-- Net outflow at a vertex, summing over individually tagged arcs. -/
noncomputable def netOutflow {V A : Type*} [Fintype A]
    (tail head : A → V) (f : A → ℤ) (vertex : V) : ℤ := by
  classical
  exact (∑ a, if tail a = vertex then f a else 0) -
    ∑ a, if head a = vertex then f a else 0

/-- An integer flow respects demands and capacities and conserves flow away from its terminals. -/
def IsFlow {V A : Type*} [Fintype A] (tail head : A → V)
    (demand capacity : A → ℤ) (s t : V) (f : A → ℤ) : Prop :=
  (∀ a, demand a ≤ f a ∧ f a ≤ capacity a) ∧
    ∀ vertex, vertex ≠ s → vertex ≠ t → netOutflow tail head f vertex = 0

/-- Forward copies are tagged by `Sum.inl`, backward copies by `Sum.inr`. -/
def IsResidualArc {A : Type*} (demand capacity f : A → ℤ) : A ⊕ A → Prop :=
  Sum.elim (fun a => f a < capacity a) (fun a => demand a < f a)

/-- Residual adjacency lists enumerate active tagged copies, retaining parallel arcs. -/
noncomputable def residualGraph {V A : Type*} [Fintype V] [Fintype A]
    (tail head : A → V) (demand capacity f : A → ℤ) : DirectedAdjacency V := by
  classical
  exact {
    vertices := (Finset.univ : Finset V).toList
    vertices_nodup := Finset.nodup_toList _
    vertices_complete := fun vertex => Finset.mem_toList.mpr (Finset.mem_univ vertex)
    adjacency := fun vertex =>
      (((Finset.univ : Finset (A ⊕ A)).toList.filter fun copy =>
        IsResidualArc demand capacity f copy ∧ Sum.elim tail head copy = vertex).map
        (Sum.elim head tail))
  }

/-- **Changing a unit arc of a fixed-value integer flow.** In a finite directed multigraph
with tagged arcs, distinct terminals, and integer bounds `0 ≤ demand ≤ capacity`, let `f`
be a feasible flow of value `φ` and let `a` have bounds `[0, 1]`. If `f a = 0`, a feasible
flow of value `φ` using `a` exists exactly when the head reaches the tail in the residual
graph, equivalently when the endpoints are strongly connected. If `f a = 1`, a feasible
flow of value `φ` avoiding `a` exists exactly when the tail reaches the head, equivalently
when the endpoints are strongly connected. Each case has exactly its indicated residual
copy of `a`, so the closing path completes a cycle without cancellation on `a`.
Parallel arcs, antiparallel arcs, and loops are allowed.

W.-J. van Hoeve and I. Katriel, "Global constraints", in *Handbook of Constraint
Programming* (2006), Chapter 6, §§7.1.2 and 7.3.2, Theorems 2 and 9 of the author copy,
doi:10.1016/S1574-6526(06)80010-6. M. J. Maher, N. Narodytska, C.-G. Quimper and T. Walsh,
"Flow-based propagators for the SEQUENCE and related global constraints", *CP 2008*,
§2 of arXiv:0909.4452v1, doi:10.1007/978-3-540-85958-1_11. -/
public theorem_wanted unitArc_fixedValue_switch_iff
    {V A : Type*} [Fintype V] [Fintype A]
    (tail head : A → V) (demand capacity : A → ℤ)
    (s t : V) (hst : s ≠ t)
    (hbound : ∀ b, 0 ≤ demand b ∧ demand b ≤ capacity b)
    (f : A → ℤ) (φ : ℤ) (hf : IsFlow tail head demand capacity s t f)
    (hvalue : netOutflow tail head f s = φ)
    (a : A) (hdemand : demand a = 0) (hcapacity : capacity a = 1) :
    (f a = 0 →
      (IsResidualArc demand capacity f (Sum.inl a) ∧
        ¬IsResidualArc demand capacity f (Sum.inr a)) ∧
      ((∃ g : A → ℤ, IsFlow tail head demand capacity s t g ∧
          netOutflow tail head g s = φ ∧ g a = 1) ↔
        (residualGraph tail head demand capacity f).Reachable (head a) (tail a)) ∧
      ((residualGraph tail head demand capacity f).Reachable (head a) (tail a) ↔
        StronglyConnected (residualGraph tail head demand capacity f) (tail a) (head a))) ∧
    (f a = 1 →
      (IsResidualArc demand capacity f (Sum.inr a) ∧
        ¬IsResidualArc demand capacity f (Sum.inl a)) ∧
      ((∃ g : A → ℤ, IsFlow tail head demand capacity s t g ∧
          netOutflow tail head g s = φ ∧ g a = 0) ↔
        (residualGraph tail head demand capacity f).Reachable (tail a) (head a)) ∧
      ((residualGraph tail head demand capacity f).Reachable (tail a) (head a) ↔
        StronglyConnected (residualGraph tail head demand capacity f) (tail a) (head a)))

end Cslib.Algorithms.Lean.Graph.UnitArcFlow
