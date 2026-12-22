/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Graph.OddGirthBFS
import CSLibExt.Algorithms.Lean.Graph.DirectedAdjacency.SimpleGraph
import Mathlib.Data.Fin.VecNotation

/-! The least candidate over all roots matters, and unreached edges must not count. -/

namespace Cslib.Algorithms.Lean.BreadthFirstSearch.OddGirthTests

private def graph {n : ℕ} (adj : Fin n → List (Fin n)) : DirectedAdjacency (Fin n) where
  vertices := List.finRange n
  vertices_nodup := List.nodup_finRange n
  vertices_complete := List.mem_finRange
  adjacency := adj

-- A triangle on 2,3,4 with a two-edge handle from 0 and an isolated vertex 5.
-- The duplicate adjacency at 3 does not change the answer. At 0 the two shortest
-- paths share the entire handle, so their closed walk has length 7, not the girth 3.
private def handled : DirectedAdjacency (Fin 6) :=
  graph ![[1],[0,2],[1,3,4],[2,4,4],[2,3],[]]

example : (oddLayerRow handled 0).min? = some 7 ∧ oddLayerRow handled 5 = [] ∧
    oddGirthBFS handled = some 3 := by
  delta oddGirthBFS oddLayerRow
  simp only [bfs_eq_bfsModel]; decide

-- A chordless pentagon, with mathematically certified attainment by a simple cycle.
private def pentagon : DirectedAdjacency (Fin 5) := graph ![[1,4],[0,2],[1,3],[2,4],[3,0]]

private theorem girth5 : oddGirthBFS pentagon = some 5 := by
  delta oddGirthBFS oddLayerRow
  simp only [bfs_eq_bfsModel]; decide

example : IsLeast pentagon.toSimpleGraph.oddCycleLengths 5 := by
  apply (oddGirthBFS_eq_some_iff _ 5).mp girth5
  intro u v
  have symm : Std.Symm pentagon.Edge :=
    ⟨(by decide : ∀ i j, pentagon.Edge i j → pentagon.Edge j i)⟩
  have irrefl : Std.Irrefl pentagon.Edge := ⟨(by decide : ∀ i, ¬pentagon.Edge i i)⟩
  exact (DirectedAdjacency.toSimpleGraph_adj_iff_edge symm irrefl).symm

-- The square has cycles but no odd cycle. The isolated root cannot see any of its edges.
private def square : DirectedAdjacency (Fin 5) := graph ![[1,3],[0,2],[1,3],[2,0],[]]

example : oddGirthBFS square = none ∧ oddLayerRow square 4 = [] ∧
    oddGirthBFS (graph (n := 0) (fun _ => [])) = none := by
  delta oddGirthBFS oddLayerRow
  simp only [bfs_eq_bfsModel]; decide

end Cslib.Algorithms.Lean.BreadthFirstSearch.OddGirthTests
