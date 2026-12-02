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

-- A valid one-slot queue exercises the public bounds without any binary-heap assumptions.
private def oneSlotCalls : QueueCalls (Option (WithTop ℕ)) 1 where
  empty := none
  insert := fun _ _ a => some (some a)
  extractMin := fun q => q.map fun a => ((a, 0), none)
  decreaseKey := fun _ _ b => some (some (b : WithTop ℕ))

private theorem oneSlotCalls_valid : oneSlotCalls.Valid (fun q _ => q) := by
  constructor
  · intro v
    rfl
  · intro q v a _
    refine ⟨some a, rfl, fun w => ?_⟩
    simp [Subsingleton.elim w v]
  · rintro q ⟨v, a, ha⟩
    change q = some a at ha
    subst q
    refine ⟨a, 0, none, rfl, rfl, ?_, ?_⟩
    · intro _ b hb
      exact le_of_eq (Option.some.inj hb)
    · intro w
      simp [Subsingleton.elim w 0]
  · intro q v a b _ _
    refine ⟨some (b : WithTop ℕ), rfl, fun w => ?_⟩
    simp [Subsingleton.elim w v]

private def edgelessSingleton : DirectedAdjacency (Fin 1) where
  vertices := List.finRange 1
  vertices_nodup := List.nodup_finRange _
  vertices_complete := by simp
  adjacency := fun _ => []

-- With one vertex and no entries, there are no scans or decreases (at any decrease price).
example (ins ext dec : ℕ) :
    ∃ r, runWithQueue oneSlotCalls edgelessSingleton (fun _ _ => 0) 0 = some r ∧
      r.counts.insertions = 1 ∧ r.counts.extractions = 1 ∧ r.counts.scans = 0 ∧
      r.counts.decreases = 0 ∧ r.counts.chargedCost ins ext dec ≤ ins + ext + 4 := by
  obtain ⟨r, hr, hi, he, hscan, hdec, _, _⟩ :=
    runWithQueue_operation_bounds oneSlotCalls _ oneSlotCalls_valid edgelessSingleton
      (fun _ _ => 0) 0
  have hentries : edgelessSingleton.adjacencyEntryCount = 0 := rfl
  refine ⟨r, hr, hi, he, hscan.trans hentries, Nat.eq_zero_of_le_zero (hentries ▸ hdec), ?_⟩
  simpa [hentries] using
    runWithQueue_chargedCost_le oneSlotCalls _ oneSlotCalls_valid edgelessSingleton
      (fun _ _ => 0) 0 r hr ins ext dec

end Cslib.Algorithms.Lean.DirectedAdjacency.DijkstraPriorityQueue
