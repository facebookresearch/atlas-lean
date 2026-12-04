/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# Asynchronous majority dynamics on finite graphs

A profile is a finset of vertices with opinion 1. A step flips a vertex whose neighbors
strictly favor the other opinion. In a stable profile every vertex keeps its opinion.

Promoted from this repository's FormalizedPapers formalization of Auletta, Caragiannis,
Ferraioli, Galdi, and Persiano, *Minority Becomes Majority in Social Networks*
(arXiv:1402.4050v4, Definition 1 and the dynamics in the preliminaries).
-/

@[expose] public section

namespace SimpleGraph.MajorityDynamics

/-- The five forbidden graph classes of Auletta et al., Definition 1: the edgeless graph;
the complete graph of odd order; the graphs of even order in which every vertex has degree
at least `|V| - 2`; the graphs of even order with a vertex `u` such that `G` is a clique on
`{u}ᶜ` and `u` has degree at most `2`; and the graphs of even order with a vertex `u` such
that every other vertex has degree exactly `|V| - 2`, `G` is not a clique on `{u}ᶜ`, and `u`
has degree at most `4`. -/
def Forbidden {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop := by
  letI : DecidableRel G.Adj := Classical.decRel _
  exact
    (∀ v w, ¬ G.Adj v w) ∨
    (Fintype.card V % 2 = 1 ∧ G.IsClique Set.univ) ∨
    (Fintype.card V % 2 = 0 ∧ ∀ v, (Fintype.card V : ℤ) - 2 ≤ G.degree v) ∨
    (Fintype.card V % 2 = 0 ∧ ∃ u, G.IsClique {u}ᶜ ∧ (G.degree u : ℤ) ≤ 2) ∨
    (Fintype.card V % 2 = 0 ∧ ∃ u, (∀ v, v ≠ u → (G.degree v : ℤ) = (Fintype.card V : ℤ) - 2) ∧
      ¬ G.IsClique {u}ᶜ ∧ (G.degree u : ℤ) ≤ 4)

/-- A graph is forbidden exactly when it is edgeless, complete of odd order, or belongs to
one of the three stated degree and clique classes of even order. -/
theorem forbidden_iff {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Forbidden G ↔
      (∀ v w, ¬ G.Adj v w) ∨
      (Fintype.card V % 2 = 1 ∧ G.IsClique Set.univ) ∨
      (Fintype.card V % 2 = 0 ∧ ∀ v, (Fintype.card V : ℤ) - 2 ≤ G.degree v) ∨
      (Fintype.card V % 2 = 0 ∧ ∃ u, G.IsClique {u}ᶜ ∧ (G.degree u : ℤ) ≤ 2) ∨
      (Fintype.card V % 2 = 0 ∧ ∃ u, (∀ v, v ≠ u → (G.degree v : ℤ) = (Fintype.card V : ℤ) - 2) ∧
        ¬ G.IsClique {u}ᶜ ∧ (G.degree u : ℤ) ≤ 4) := by
  unfold Forbidden
  rw [Subsingleton.elim (Classical.decRel G.Adj) (inferInstance : DecidableRel G.Adj)]

/-- In one asynchronous update, one vertex switches to the strict majority opinion among
its neighbors. -/
def Update {V : Type*} [Fintype V] (G : SimpleGraph V) (s t : Finset V) : Prop := by
  letI := Classical.decEq V
  letI : DecidableRel G.Adj := Classical.decRel _
  exact
    (∃ v, v ∉ s ∧ G.degree v < 2 * (s.filter (G.Adj v)).card ∧ t = insert v s) ∨
    (∃ v ∈ s, 2 * (s.filter (G.Adj v)).card < G.degree v ∧ t = s.erase v)

/-- A step inserts a vertex if strictly more than half its neighbors are in the profile,
or erases it if strictly fewer than half are in the profile. -/
theorem update_iff {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj] (s t : Finset V) :
    Update G s t ↔
      (∃ v, v ∉ s ∧ G.degree v < 2 * (s.filter (G.Adj v)).card ∧ t = insert v s) ∨
      (∃ v ∈ s, 2 * (s.filter (G.Adj v)).card < G.degree v ∧ t = s.erase v) := by
  unfold Update
  rw [Subsingleton.elim (Classical.decEq V) (inferInstance : DecidableEq V),
    Subsingleton.elim (Classical.decRel G.Adj) (inferInstance : DecidableRel G.Adj)]

/-- A profile is stable if no vertex has a strict majority of neighbors with the opposite
opinion. -/
def Stable {V : Type*} [Fintype V] (G : SimpleGraph V) (s : Finset V) : Prop := by
  letI : DecidableRel G.Adj := Classical.decRel _
  exact
    (∀ v ∈ s, G.degree v ≤ 2 * (s.filter (G.Adj v)).card) ∧
    (∀ v ∉ s, 2 * (s.filter (G.Adj v)).card ≤ G.degree v)

/-- Stability allows ties. Vertices inside the profile have at least half their neighbors
inside it, and vertices outside have at most half their neighbors inside it. -/
theorem stable_iff {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset V) :
    Stable G s ↔
      (∀ v ∈ s, G.degree v ≤ 2 * (s.filter (G.Adj v)).card) ∧
      (∀ v ∉ s, 2 * (s.filter (G.Adj v)).card ≤ G.degree v) := by
  unfold Stable
  rw [Subsingleton.elim (Classical.decRel G.Adj) (inferInstance : DecidableRel G.Adj)]

/-- Opinion 1 can grow from a strict minority to at least half the vertices in a stable
profile by a finite sequence of asynchronous updates. -/
def MinorityBecomesMajority {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ s t : Finset V, 2 * s.card < Fintype.card V ∧
    Relation.ReflTransGen (Update G) s t ∧ Stable G t ∧ Fintype.card V ≤ 2 * t.card

/-- A strict minority succeeds when it can reach a stable profile of size at least half
the vertex set by asynchronous updates. -/
theorem minorityBecomesMajority_iff {V : Type*} [Fintype V] (G : SimpleGraph V) :
    MinorityBecomesMajority G ↔ ∃ s t : Finset V,
      2 * s.card < Fintype.card V ∧ Relation.ReflTransGen (Update G) s t ∧
        Stable G t ∧ Fintype.card V ≤ 2 * t.card :=
  Iff.rfl

end SimpleGraph.MajorityDynamics
