/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.GarbageCollection.ReferenceCounting

/-! # Reference-counting safety and cycle regressions -/

namespace ReferenceCountingTest

open Cslib.GarbageCollection Cslib.IMP Relation

-- A root and its direct successor survive even when the successor is not itself a root.
example {Addr : Type*} [DecidableEq Addr] (H : HeapGraph Addr)
    [DecidableRel H.graph.Adj] [DecidablePred (· ∈ H.roots)]
    {r v : ↥H.cells} (hr : r ∈ H.roots) (hrv : H.graph.Adj r v)
    {live : Finset ↥H.cells} (run : ReflTransGen (ReferenceCountStep H) Finset.univ live) :
    r ∈ live ∧ v ∈ live := by
  have hs := (reference_counting_safety_and_cycles H run).1
  exact ⟨hs r ⟨r, hr, .refl⟩, hs v ⟨r, hr, .single hrv⟩⟩

-- Cells 0 and 1 point to each other, with no roots and an isolated cell 2.
private def heap : HeapGraph (Fin 3) where
  cells := Finset.univ
  graph := ⟨fun u v => (u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 0)⟩
  roots := ∅

private abbrev Cell := ↥heap.cells

private def cell (i : Fin 3) : Cell := ⟨i, Finset.mem_univ i⟩

local instance : DecidableRel heap.graph.Adj := fun u v => by
  change Decidable ((u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 0))
  infer_instance

local instance : DecidablePred (· ∈ heap.roots) := fun _ => by
  change Decidable False
  infer_instance

example : referenceCount heap Finset.univ (cell 0) = 1 ∧
    referenceCount heap Finset.univ (cell 1) = 1 ∧
    referenceCount heap Finset.univ (cell 2) = 0 := by decide

-- The isolated garbage is reclaimable; that step leaves both cyclic garbage cells alive.
example : ∃ live : Finset Cell,
    ReflTransGen (ReferenceCountStep heap) Finset.univ live ∧
      cell 2 ∉ live ∧ cell 0 ∈ live ∧ cell 1 ∈ live ∧
      ¬ heap.Reachable (cell 0) ∧ ¬ heap.Reachable (cell 1) := by
  let live := (Finset.univ : Finset Cell).erase (cell 2)
  have run : ReflTransGen (ReferenceCountStep heap) Finset.univ live :=
    .single ⟨cell 2, Finset.mem_univ _, by decide, rfl⟩
  have h01 : heap.graph.Adj (cell 0) (cell 1) := by decide
  have h10 : heap.graph.Adj (cell 1) (cell 0) := by decide
  have keep := (reference_counting_safety_and_cycles heap run).2
  have hunreachable (v : Cell) : ¬ heap.Reachable v := by
    rintro ⟨r, hr, _⟩
    simpa [heap] using hr
  exact ⟨live, run, Finset.notMem_erase _ _, keep _ (.tail (.single h01) h10),
    keep _ (.tail (.single h10) h01), hunreachable _, hunreachable _⟩

-- Removing a live predecessor changes exactly its outgoing edge contribution. This is a
-- count identity, not permission to reclaim cell 0 while its count is positive.
example : referenceCount heap ((Finset.univ : Finset Cell).erase (cell 0)) (cell 1) = 0 := by
  have h := referenceCount_erase_add heap Finset.univ (u := cell 0) (Finset.mem_univ _) (cell 1)
  rw [if_pos (by decide : heap.graph.Adj (cell 0) (cell 1)),
    show referenceCount heap Finset.univ (cell 1) = 1 by decide] at h
  omega

end ReferenceCountingTest
