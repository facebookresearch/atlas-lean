/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.DepthFirstSearchTopologicalSort
public meta import CSLibExt.Algorithms.Lean.Graph.DepthFirstSearch

/-!
# Tests for topological sorting by depth-first search

The whole-graph decreasing finish order is computed on four small graphs and the
characterisation `isTopologicalOrder_decreasingFinishAll_iff_isAcyclic` is instantiated on each:

* a diamond `0 → 1 → 3`, `0 → 2 → 3` whose vertex list starts at the sink, so that the search
  meets edges into earlier trees and into finished vertices: the order `[0, 2, 1, 3]` is a
  topological order and the graph is acyclic;
* a directed triangle `0 → 1 → 2 → 0` with an isolated vertex: the order `[0, 1, 2, 3]` puts the
  edge `2 → 0` backwards, and the graph has a directed cycle;
* a single vertex with a self-loop, listed twice in its adjacency list: no list is a topological
  order, and the graph has a directed cycle of length one;
* the empty graph: the empty order is a topological order, and the graph is acyclic.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.DepthFirstSearchTopologicalSortTests

open DepthFirstSearch TopologicalSort

/-- The diamond `0 → 1 → 3`, `0 → 2 → 3`, with the vertex list `[3, 1, 0, 2]`. -/
def diamond : DirectedAdjacency (Fin 4) where
  vertices := [3, 1, 0, 2]
  vertices_nodup := by decide
  vertices_complete := by decide
  adjacency
    | 0 => [1, 2]
    | 1 => [3]
    | 2 => [3]
    | 3 => []

-- The search finishes `3`, then `1` (whose edge to `3` enters the finished first tree), then `2`
-- inside the tree of `0`, then `0`.
#guard (dfsAll diamond).postorder == [3, 1, 2, 0]
#guard decreasingFinishAll diamond == [0, 2, 1, 3]

/-- A topological order of the diamond, given by hand. -/
theorem diamond_isTopologicalOrder : IsTopologicalOrder diamond [0, 1, 2, 3] := by
  unfold IsTopologicalOrder DirectedAdjacency.Edge
  decide

theorem diamond_isAcyclic : IsAcyclic diamond :=
  (isTopologicalOrder_decreasingFinishAll_iff_isAcyclic diamond).2.2
    ⟨_, diamond_isTopologicalOrder⟩

example : IsTopologicalOrder diamond (decreasingFinishAll diamond) :=
  (isTopologicalOrder_decreasingFinishAll_iff_isAcyclic diamond).1.2 diamond_isAcyclic

/-- The directed triangle `0 → 1 → 2 → 0` and the isolated vertex `3`, with the vertex list
`[3, 0, 1, 2]`. -/
def triangle : DirectedAdjacency (Fin 4) where
  vertices := [3, 0, 1, 2]
  vertices_nodup := by decide
  vertices_complete := by decide
  adjacency
    | 0 => [1]
    | 1 => [2]
    | 2 => [0]
    | 3 => []

-- The edge `2 → 0` goes from a later vertex of the order back to an earlier one.
#guard (dfsAll triangle).postorder == [3, 2, 1, 0]
#guard decreasingFinishAll triangle == [0, 1, 2, 3]

theorem triangle_not_isAcyclic : ¬ IsAcyclic triangle := by
  intro hacyclic
  apply hacyclic
  refine ⟨[0, 1, 2], (directedCycleIn_iff triangle triangle.vertices [0, 1, 2]).2 ?_⟩
  simp [triangle, DirectedAdjacency.Edge]

example : ¬ IsTopologicalOrder triangle (decreasingFinishAll triangle) := fun h =>
  triangle_not_isAcyclic ((isTopologicalOrder_decreasingFinishAll_iff_isAcyclic triangle).1.1 h)

example : ¬ ∃ order, IsTopologicalOrder triangle order := fun h =>
  triangle_not_isAcyclic ((isTopologicalOrder_decreasingFinishAll_iff_isAcyclic triangle).2.2 h)

/-- A single vertex with a self-loop, entered twice in its adjacency list. -/
def selfLoop : DirectedAdjacency (Fin 1) where
  vertices := [0]
  vertices_nodup := by decide
  vertices_complete := by decide
  adjacency _ := [0, 0]

#guard decreasingFinishAll selfLoop == [0]

-- The only list of all vertices puts the self-loop's tail and head at the same position.
example : ¬ IsTopologicalOrder selfLoop [0] := by
  unfold IsTopologicalOrder DirectedAdjacency.Edge
  decide

theorem selfLoop_not_isAcyclic : ¬ IsAcyclic selfLoop := by
  intro hacyclic
  apply hacyclic
  refine ⟨[0], (directedCycleIn_iff selfLoop selfLoop.vertices [0]).2 ?_⟩
  simp [selfLoop, DirectedAdjacency.Edge]

example : ¬ IsTopologicalOrder selfLoop (decreasingFinishAll selfLoop) := fun h =>
  selfLoop_not_isAcyclic ((isTopologicalOrder_decreasingFinishAll_iff_isAcyclic selfLoop).1.1 h)

/-- The graph with no vertices. -/
def emptyGraph : DirectedAdjacency (Fin 0) where
  vertices := []
  vertices_nodup := List.nodup_nil
  vertices_complete v := nomatch v
  adjacency v := nomatch v

#guard decreasingFinishAll emptyGraph == []

example : IsAcyclic emptyGraph :=
  (isTopologicalOrder_decreasingFinishAll_iff_isAcyclic emptyGraph).2.2
    ⟨[], by unfold IsTopologicalOrder DirectedAdjacency.Edge; decide⟩

end Cslib.Algorithms.Lean.DepthFirstSearchTopologicalSortTests
