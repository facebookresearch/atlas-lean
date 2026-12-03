/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Graph.ShortestPath.DijkstraPriorityQueueCosts
public meta import CSLibExt.Algorithms.Lean.Graph.ShortestPath.DijkstraPriorityQueueCosts
public meta import CSLibExt.Algorithms.Lean.Graph.DirectedAdjacency
public meta import Mathlib.Algebra.GroupWithZero.Nat

/-! The operation counts include repeated entries, loops, and the unreachable vertex's list. -/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.DirectedAdjacency.DijkstraPriorityQueue

private def testGraph : DirectedAdjacency (Fin 4) where
  vertices := List.finRange 4
  vertices_nodup := List.nodup_finRange _
  vertices_complete := by simp
  adjacency u := if u = 0 then [1, 1, 2, 0] else if u = 2 then [1, 2] else if u = 3 then [0] else []

private def testWeights (u v : Fin 4) : ℕ :=
  if u = 0 ∧ v = 1 then 5 else if u = v then 0 else 1

private def testRun : Option (Result 4) := run testGraph testWeights 0

-- Vertex 2 improves the earlier route to vertex 1. Vertex 3 is extracted with infinite key.
#guard testRun.map (fun r => r.distance.toList) == some [0, 2, 1, ⊤]

-- The repeated arc 0 → 1 and the loops are scanned, but they do not cause extra decreases.
#guard testGraph.adjacencyEntryCount == 7
#guard testRun.map Result.counts == some
  { insertions := 4, extractions := 4, decreases := 3, scans := 7,
    tableQueries := 17, graphQueries := 21 }

#guard testRun.map (fun r => r.counts.chargedCost 3 7 11) == some 111

private def brokenCalls : QueueCalls Unit 4 where
  empty := ()
  insert := fun _ _ _ => some ()
  extractMin := fun _ => none
  decreaseKey := fun _ _ _ => some ()

-- A queue with no return from extract-min must not yield an apparently complete run.
#guard !(runWithQueue brokenCalls testGraph testWeights 0).isSome

end Cslib.Algorithms.Lean.DirectedAdjacency.DijkstraPriorityQueue
