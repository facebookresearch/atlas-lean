/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DataStructures.RecursiveVanEmdeBoas

/-!
# Tests for recursive van Emde Boas trees

Check cached extrema and exact represented sets in the base universe, inspect the
summary and clusters across updates, and check both recursive branches of successor.
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.RecursiveVanEmdeBoasTests

open RecursiveVanEmdeBoas

example : universeSize 0 = 2 ∧ universeSize 1 = 4 ∧ universeSize 2 = 16 := by decide

example : (empty : RecursiveVanEmdeBoas 0).contents = ∅ := by decide

example : (empty : RecursiveVanEmdeBoas 0).min? = none ∧
    (empty : RecursiveVanEmdeBoas 0).max? = none ∧
    (empty : RecursiveVanEmdeBoas 0).successor 0 = none := by decide

example : (insert 1 (empty : RecursiveVanEmdeBoas 0)).contents = {1} := by decide

example : (insert 0 (insert 1 (empty : RecursiveVanEmdeBoas 0))).contents = {0, 1} := by decide

example : (delete 0 (.leaf 0 1)).min? = some 1 ∧
    (delete 0 (.leaf 0 1)).max? = some 1 ∧ (delete 1 (.leaf 1 1)).contents = ∅ := by decide

example : (delete 1 (.leaf 0 1)).contents = {0} ∧ (.leaf 0 1 : RecursiveVanEmdeBoas 0).Valid := by
  refine ⟨by decide, ?_⟩
  change (0 : Fin 2) ≤ 1
  decide

-- Check the singleton's caches, summary, and both clusters directly.
example : (match singletonTree (d := 1) 2 with
    | .empty => false
    | .node least greatest summary clusters =>
      decide (least = 2 ∧ greatest = 2 ∧ summary.contents = ∅ ∧
        (clusters 0).contents = ∅ ∧ (clusters 1).contents = ∅)) = true := by decide +kernel

-- The caches and summary are otherwise correct, but cluster 0 repeats the cached minimum.
private def duplicatedMinimum : RecursiveVanEmdeBoas 1 :=
  .node 0 3 (.leaf 0 1) fun i => .leaf i i

example : ¬ duplicatedMinimum.Valid := by
  intro h
  rw [duplicatedMinimum, Valid] at h
  have hlt := (h.2.2.2.1 0 (by decide)).1
  exact (lt_irrefl _) hlt

-- Insert below the cached minimum of a singleton. The old key moves to cluster 1 with low half 1.
private def lowered : RecursiveVanEmdeBoas 1 := insert 0 (singletonTree 3)

example : lowered.contents = {0, 3} ∧ lowered.min? = some 0 ∧ lowered.max? = some 3 := by decide

example : (match lowered with
    | .empty => false
    | .node _ _ summary clusters =>
      decide (summary.contents = {1} ∧ (clusters 0).contents = ∅ ∧ (clusters 1).contents = {1})) =
    true := by decide +kernel

-- Deleting the only key in cluster 1 drops that cluster's summary entry, even though it is
-- not the only summary entry. The maximum falls back to the last remaining cluster.
private def twoClusters : RecursiveVanEmdeBoas 1 := insert 1 lowered

example : (match delete 3 twoClusters with
    | .empty => false
    | .node least greatest summary clusters =>
      decide (least = 0 ∧ greatest = 1 ∧ summary.contents = {0} ∧
        (clusters 0).contents = {1} ∧ (clusters 1).contents = ∅)) = true := by decide +kernel

-- Deleting the top-level minimum promotes the first cluster minimum and removes its old copy.
example : (match delete 0 twoClusters with
    | .empty => false
    | .node least greatest summary clusters =>
      decide (least = 1 ∧ greatest = 3 ∧ summary.contents = {1} ∧ (clusters 0).contents = ∅ ∧
        (clusters 1).contents = {1})) = true := by decide +kernel

example : (delete 3 lowered).contents = {0} ∧ (delete 3 lowered).max? = some 0 ∧
    (delete 0 (delete 3 lowered)).contents = ∅ := by decide +kernel

-- Both offsets are occupied in cluster 1. Insert and delete without changing its summary index.
private def sameCluster : RecursiveVanEmdeBoas 1 := insert 2 lowered

example : (match sameCluster with
    | .empty => false
    | .node _ _ summary clusters =>
      decide (summary.contents = {1} ∧ (clusters 1).contents = {0, 1})) = true := by decide +kernel

example : (match delete 3 sameCluster with
    | .empty => false
    | .node _ greatest summary clusters =>
      decide (greatest = 2 ∧ summary.contents = {1} ∧ (clusters 1).contents = {0})) = true := by
  decide +kernel

example : sameCluster.successor 2 = some 3 ∧ sameCluster.successor 1 = some 2 ∧
    sameCluster.successor 3 = none := by decide

-- A client over 16 keys that recurses through a positive-depth summary. Keys 5 and 10 occupy
-- clusters 1 and 2, respectively; key 1 is outside all clusters.
example :
    let t : RecursiveVanEmdeBoas 2 := insert 5 (insert 1 (insert 10 empty))
    t.member 1 = true ∧ t.member 10 = true ∧ t.member 8 = false ∧
      t.successor 0 = some 1 ∧ t.successor 5 = some 10 := by
  decide

end Cslib.Algorithms.Lean.RecursiveVanEmdeBoasTests
