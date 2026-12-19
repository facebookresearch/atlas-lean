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

-- Cells 0 and 1 both point to 2; cell 3 has only a self-loop. There are no roots.
private def countHeap : HeapGraph (Fin 4) where
  cells := Finset.univ
  graph := ⟨fun u v => ((u.val = 0 ∨ u.val = 1) ∧ v.val = 2) ∨ (u.val = 3 ∧ v.val = 3)⟩
  roots := ∅

private abbrev CountCell := ↥countHeap.cells

private def countCell (i : Fin 4) : CountCell := ⟨i, Finset.mem_univ i⟩

local instance : DecidableRel countHeap.graph.Adj := fun u v => by
  change Decidable (((u.val = 0 ∨ u.val = 1) ∧ v.val = 2) ∨ (u.val = 3 ∧ v.val = 3))
  infer_instance

local instance : DecidablePred (· ∈ countHeap.roots) := fun _ => by
  change Decidable False
  infer_instance

private def afterFirst : Finset CountCell := Finset.univ.erase (countCell 0)
private def afterSecond : Finset CountCell := afterFirst.erase (countCell 1)

private theorem firstStep : ReferenceCountStep countHeap Finset.univ afterFirst :=
  ⟨countCell 0, Finset.mem_univ _, by decide, rfl⟩

private theorem secondStep : ReferenceCountStep countHeap afterFirst afterSecond :=
  ⟨countCell 1, by decide, by decide, rfl⟩

-- These are legal zero-count removals, not just hypothetical changes to the counts.
example : ReflTransGen (ReferenceCountStep countHeap) Finset.univ afterSecond ∧
    referenceCount countHeap Finset.univ (countCell 2) = 2 ∧
    referenceCount countHeap afterFirst (countCell 2) = 1 ∧
    referenceCount countHeap afterSecond (countCell 2) = 0 ∧
    referenceCount countHeap Finset.univ (countCell 3) = 1 ∧
    referenceCount countHeap afterFirst (countCell 3) = 1 ∧
    referenceCount countHeap afterSecond (countCell 3) = 1 := by
  refine ⟨.tail (.single firstStep) secondStep, ?_⟩
  decide

-- Removing the already absent predecessor changes no count and cannot be a legal step.
example : (∀ target, referenceCount countHeap (afterFirst.erase (countCell 0)) target =
    referenceCount countHeap afterFirst target) ∧
    ¬ ReferenceCountStep countHeap afterFirst (afterFirst.erase (countCell 0)) := by
  have habsent : countCell 0 ∉ afterFirst := Finset.notMem_erase _ _
  have hsame : afterFirst.erase (countCell 0) = afterFirst := Finset.erase_eq_of_notMem habsent
  rw [hsame]
  refine ⟨fun _ => rfl, ?_⟩
  rintro ⟨v, hv, _, he⟩
  have hmem : v ∈ afterFirst.erase v := he ▸ hv
  exact (Finset.notMem_erase _ _) hmem

-- One self-edge is a nonempty closed walk, even in a heap with no reachable cells.
example : ¬ countHeap.Reachable (countCell 3) ∧ countCell 3 ∈ afterSecond := by
  have run : ReflTransGen (ReferenceCountStep countHeap) Finset.univ afterSecond :=
    .tail (.single firstStep) secondStep
  refine ⟨?_, (reference_counting_safety_and_cycles countHeap run).2 _ (.single (by decide))⟩
  rintro ⟨r, hr, _⟩
  simpa [countHeap] using hr

-- The chain 0 → 1 → 2 leads from the sole root 0. Cell 3 is isolated.
private def chainHeap : HeapGraph (Fin 4) where
  cells := Finset.univ
  graph := ⟨fun u v => (u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 2)⟩
  roots := {v | v.val = 0}

private abbrev ChainCell := ↥chainHeap.cells

private def chainCell (i : Fin 4) : ChainCell := ⟨i, Finset.mem_univ i⟩

local instance : DecidableRel chainHeap.graph.Adj := fun u v => by
  change Decidable ((u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 2))
  infer_instance

local instance : DecidablePred (· ∈ chainHeap.roots) := fun v => by
  change Decidable (v.val = 0)
  infer_instance

example : ∃ live : Finset ChainCell,
    ReflTransGen (ReferenceCountStep chainHeap) Finset.univ live ∧
      chainCell 3 ∉ live ∧ chainCell 0 ∈ live ∧ chainCell 1 ∈ live ∧ chainCell 2 ∈ live := by
  let live := (Finset.univ : Finset ChainCell).erase (chainCell 3)
  have run : ReflTransGen (ReferenceCountStep chainHeap) Finset.univ live :=
    .single ⟨chainCell 3, Finset.mem_univ _, by decide, rfl⟩
  have hr : chainCell 0 ∈ chainHeap.roots := by decide
  have h01 : chainHeap.graph.Adj (chainCell 0) (chainCell 1) := by decide
  have h12 : chainHeap.graph.Adj (chainCell 1) (chainCell 2) := by decide
  have keep := (reference_counting_safety_and_cycles chainHeap run).1
  exact ⟨live, run, Finset.notMem_erase _ _, keep _ ⟨_, hr, .refl⟩,
    keep _ ⟨_, hr, .single h01⟩, keep _ ⟨_, hr, .tail (.single h01) h12⟩⟩

end ReferenceCountingTest
