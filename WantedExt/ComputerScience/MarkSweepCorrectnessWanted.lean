/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Languages.GarbageCollection.MarkPhase
public import Mathlib.Data.Finset.Filter

set_option autoImplicit false

@[expose] public section

namespace Cslib.GarbageCollection.MarkSweepWanted

open Cslib.IMP

/-- The remaining marks and the free list accumulated by sweeping. -/
structure SweepState (Cell : Type*) where
  marked : Finset Cell
  free : List Cell

/-- Examining a marked cell clears its mark; examining an unmarked cell reclaims it. -/
def sweepStep {Cell : Type*} [DecidableEq Cell] (s : SweepState Cell) (v : Cell) :
    SweepState Cell :=
  if v ∈ s.marked then ⟨s.marked.erase v, s.free⟩ else ⟨s.marked, v :: s.free⟩

/-- Examine the cells in `order`, starting with the given marks and an empty free list. -/
def sweep {Cell : Type*} [DecidableEq Cell] (order : List Cell) (marked : Finset Cell) :
    SweepState Cell :=
  order.foldl sweepStep ⟨marked, []⟩

/-- An address is reachable when its allocated cell is reachable in the prerequisite heap model. -/
def reachableAddress {Addr : Type*} (H : HeapGraph Addr) (a : Addr) : Prop :=
  ∃ ha : a ∈ H.cells, H.Reachable ⟨a, ha⟩

/-- An allocated address designated as a root. -/
def rootAddress {Addr : Type*} (H : HeapGraph Addr) (a : Addr) : Prop :=
  ∃ ha : a ∈ H.cells, (⟨a, ha⟩ : {x // x ∈ H.cells}) ∈ H.roots

/-- The pointer relation expressed on addresses, allowing comparison of different heaps. -/
def pointsTo {Addr : Type*} (H : HeapGraph Addr) (a b : Addr) : Prop :=
  ∃ (ha : a ∈ H.cells) (hb : b ∈ H.cells), H.graph.Adj ⟨a, ha⟩ ⟨b, hb⟩

open scoped Classical in
/-- Reclaim the free list by restricting the heap to the surviving cells, retaining their
pointer edges and root designations. -/
noncomputable def reclaim {Addr : Type*} (H : HeapGraph Addr)
    (free : List {a // a ∈ H.cells}) : HeapGraph Addr where
  cells := H.cells.filter fun a => ∃ ha : a ∈ H.cells, (⟨a, ha⟩ : {x // x ∈ H.cells}) ∉ free
  graph := ⟨fun u v => H.graph.Adj ⟨u.1, Finset.mem_of_mem_filter u.1 u.2⟩
    ⟨v.1, Finset.mem_of_mem_filter v.1 v.2⟩⟩
  roots := {v | (⟨v.1, Finset.mem_of_mem_filter v.1 v.2⟩ : {x // x ∈ H.cells}) ∈ H.roots}

/-- **Correctness of mark-sweep collection.** With the mutator paused throughout, run the
prerequisite mark phase on a fixed finite heap `H`, using either a stack or a queue, then sweep
all allocated cells. Both enumerations list every cell exactly once and may differ. The mark
phase terminates within `H.cells.card` steps and marks exactly the root-reachable cells.
Sweeping reclaims exactly the unreachable cells onto its initially empty free list and clears
all marks. The surviving addresses are exactly the original reachable addresses; reachability,
pointers from reachable cells (hence the successor relation restricted to them), and roots are
unchanged. The fixed `H` models the stop-the-world assumption; no nonempty-root or acyclicity
assumption is needed.

Source: ATLAS, "Correctness of mark-sweep collection"; P. R. Wilson, *Uniprocessor garbage
collection techniques*, IWMM 92, LNCS 637, Springer, 1992, extended version, §2.2,
https://www.cs.cmu.edu/~fp/courses/15411-f14/misc/wilson94-gc.pdf;
R. Jones, A. Hosking and E. Moss, *The Garbage Collection Handbook*, CRC Press, 2011. -/
theorem_wanted mark_sweep_correct {Addr : Type*} (H : HeapGraph Addr) [DecidableEq Addr]
    [DecidablePred (· ∈ H.roots)] [DecidableRel H.graph.Adj]
    (order : List {a // a ∈ H.cells}) (hOrder : ∀ v, v ∈ order) (hNodup : order.Nodup)
    (stack : Bool) (sweepOrder : List {a // a ∈ H.cells})
    (hSweep : ∀ v, v ∈ sweepOrder) (hSweepNodup : sweepOrder.Nodup) :
    ∃ k ≤ H.cells.card,
      let m := (markStep H order stack)^[k] (markInitial H order)
      let s := sweep sweepOrder m.marked
      let H' := reclaim H s.free
      m.work = [] ∧ (∀ v, v ∈ m.marked ↔ H.Reachable v) ∧
        (∀ v, v ∈ s.free ↔ ¬ H.Reachable v) ∧ s.marked = ∅ ∧
        (∀ a, a ∈ H'.cells ↔ reachableAddress H a) ∧
        (∀ a, reachableAddress H' a ↔ reachableAddress H a) ∧
        (∀ a b, reachableAddress H a → (pointsTo H' a b ↔ pointsTo H a b)) ∧
        (∀ a, rootAddress H' a ↔ rootAddress H a)

end Cslib.GarbageCollection.MarkSweepWanted
