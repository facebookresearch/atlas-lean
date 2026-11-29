/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.DirectedAdjacency.SimpleGraph
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.DirectedAdjacencyTests
open Cslib.Algorithms.Lean.DirectedAdjacency

#check instDecidableRelEdge
#check reachable_iff_reflTransGen_toDigraph
#check toSimpleGraph
#check toSimpleGraph_adj
#check instDecidableRelToSimpleGraphAdj
#check toSimpleGraph_adj_iff_edge
#check eq_toSimpleGraph_of_adj_iff
#check toSimpleGraph_eq_fromEdgeSet
#check reachable_toSimpleGraph_iff
#check card_eq_vertices_length
#check adjacencyEntryCount_eq_sum
#check adjacencyEntryCount_eq_card_edges
#check adjacencyEntryCount_eq_two_mul_card_edgeFinset

private def example4 : DirectedAdjacency (Fin 4) where
  vertices := [0, 1, 2, 3]
  vertices_nodup := by decide
  vertices_complete := by decide
  adjacency
    | 0 => [1, 1, 0]
    | 1 => [0, 2]
    | 2 => [1]
    | 3 => []

private theorem example4_symm : Std.Symm example4.Edge := ⟨by decide⟩

/-- Like `example4` but loopless: symmetric, loopless, with one duplicate entry. -/
private def example4dup : DirectedAdjacency (Fin 4) where
  vertices := [0, 1, 2, 3]
  vertices_nodup := by decide
  vertices_complete := by decide
  adjacency
    | 0 => [1, 1]
    | 1 => [0, 2]
    | 2 => [1]
    | 3 => []

example : Fintype.card (Fin 4) = example4.vertices.length := card_eq_vertices_length
example : example4.adjacencyEntryCount = 6 := by decide
example : (Finset.univ.filter fun p : Fin 4 × Fin 4 => example4.Edge p.1 p.2).card = 5 := by decide
example : example4.toSimpleGraph.edgeFinset = {s(0, 1), s(1, 2)} := by decide
example : example4.Edge 0 0 ∧ ¬example4.toSimpleGraph.Adj 0 0 := by decide
-- Duplicate entries alone break the two-times identity (5 ≠ 4): this graph is
-- symmetric and loopless, only the duplicate-free hypothesis fails.
example : example4dup.adjacencyEntryCount ≠
    2 * example4dup.toSimpleGraph.edgeFinset.card := by decide
example : example4.toSimpleGraph.Reachable 0 2 :=
  (reachable_toSimpleGraph_iff example4_symm).mpr
    ((Relation.ReflTransGen.single (show example4.Edge 0 1 by decide)).tail
      (show example4.Edge 1 2 by decide))
example : ¬example4.Reachable 0 3 := fun h =>
  (by decide : ¬example4.toSimpleGraph.Reachable 0 3)
    ((reachable_toSimpleGraph_iff example4_symm).mpr h)

end Cslib.Algorithms.Lean.DirectedAdjacencyTests
