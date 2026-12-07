/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Graph.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Logic.Relation

/-!
# Cycles, cacti, and cycle and tree edges of a multigraph

A cycle of length at least two is represented by its edge set, so two parallel edges between
distinct vertices form a cycle. A cactus is a connected multigraph in which each edge lies on at
most one such cycle. An edge is a cycle edge if it lies on some such cycle, and a tree edge
otherwise.
-/

@[expose] public section

namespace WeightedCactus

/-- A cycle of length at least two, represented by its edge set. The vertices and edges of
its cyclic traversal are distinct. Addition in `Fin (n + 2)` wraps around, so the last edge
returns to the first vertex. Two distinct parallel edges between distinct vertices form a
cycle. Edge sets identify traversals differing by starting vertex or direction. -/
def IsCycle {V E : Type*} (H : Graph V E) (C : Set E) : Prop :=
  ∃ (n : ℕ) (v : Fin (n + 2) → V) (e : Fin (n + 2) → E),
    Function.Injective v ∧ Function.Injective e ∧
      (∀ i, H.IsLink (e i) (v i) (v (i + 1))) ∧ Set.range e = C

/-- A cactus is a connected multigraph in which each edge lies on at most one cycle of
length at least two. Connectedness means a nonempty vertex set with reachability between
all its vertices, including isolated vertices. No finiteness or looplessness is imposed. -/
def IsCactus {V E : Type*} (H : Graph V E) : Prop :=
  H.vertexSet.Nonempty ∧
    (∀ u ∈ H.vertexSet, ∀ v ∈ H.vertexSet, Relation.ReflTransGen H.Adj u v) ∧
    ∀ (e : E) (C D : Set E), IsCycle H C → IsCycle H D → e ∈ C → e ∈ D → C = D

/-- A cycle edge is an edge belonging to a cycle of length at least two. -/
def IsCycleEdge {V E : Type*} (H : Graph V E) (e : E) : Prop :=
  e ∈ H.edgeSet ∧ ∃ C : Set E, IsCycle H C ∧ e ∈ C

/-- A tree edge is an edge belonging to no cycle of length at least two. -/
def IsTreeEdge {V E : Type*} (H : Graph V E) (e : E) : Prop :=
  e ∈ H.edgeSet ∧ ¬ IsCycleEdge H e

end WeightedCactus
