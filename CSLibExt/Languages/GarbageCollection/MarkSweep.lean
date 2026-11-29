/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Languages.GarbageCollection.MarkPhase
public import CSLibExt.Languages.IMP.HeapGraph.Observable

/-!
# Correctness of mark-sweep collection

A stop-the-world mark-sweep collection on a fixed finite heap graph has two phases. The mark
phase of `CSLibExt.Languages.GarbageCollection.MarkPhase` marks exactly the cells reachable from
the roots. The sweep phase (`sweep`) then examines every cell, in a given order that lists each
allocated cell exactly once: it reclaims each unmarked cell onto the free list and clears the
mark of each marked cell. The heap after the collection (`reclaim`) is the restriction of the
heap graph to the cells that are not on the free list.

Sweeping frees exactly the unmarked cells (`mem_sweep_free`) and leaves no cell marked
(`sweep_marked_eq_empty`). Composed with the mark phase (`mark_sweep_correct`), the collection
reclaims exactly the cells that are not reachable, leaves no mark, and leaves the observable heap
of `CSLibExt.Languages.IMP.HeapGraph.Observable`: the reachable cells, the pointers among them
and the roots. With no garbage nothing is reclaimed (`mark_sweep_of_forall_reachable`); with no
roots every cell is reclaimed (`mark_sweep_of_roots_eq_empty`).

Tri-color invariants and concurrent or on-the-fly marking, copying, compaction, generational and
reference-counting collection, and allocation from the free list are not modeled.

## References

* P. R. Wilson, *Uniprocessor garbage collection techniques*, in *Memory Management (IWMM 92)*,
  Lecture Notes in Computer Science 637, Springer, 1992, pp. 1–42; §2.2 of the extended version
  for the two phases of mark-sweep collection.
* R. Jones, A. Hosking and E. Moss, *The Garbage Collection Handbook*, CRC Press, 2011.
-/

@[expose] public section

namespace Cslib.GarbageCollection

open Cslib.IMP

/-- **Sweep state.** The state of the sweep phase over cells of type `Cell` consists of the cells
that are still marked and the free list of the cells reclaimed so far. -/
structure SweepState (Cell : Type*) where
  /-- The cells still marked. -/
  marked : Finset Cell
  /-- The reclaimed cells, the most recently reclaimed first. -/
  free : List Cell

/-- **One sweep step.** Examining a cell `c` clears its mark if `c` is marked, and otherwise
reclaims `c` by adding it to the front of the free list. -/
def sweepStep {Cell : Type*} [DecidableEq Cell] (s : SweepState Cell) (c : Cell) :
    SweepState Cell :=
  if c ∈ s.marked then ⟨s.marked.erase c, s.free⟩ else ⟨s.marked, c :: s.free⟩

/-- **The sweep phase.** Starting from the marks `marked` and an empty free list, the sweep
examines the cells in the order of `order`, one `sweepStep` for each. -/
def sweep {Cell : Type*} [DecidableEq Cell] (order : List Cell) (marked : Finset Cell) :
    SweepState Cell :=
  order.foldl sweepStep ⟨marked, []⟩

/-- **The result of a sweep.** If `order` has no duplicates, then after sweeping `order` from the
marks `marked`, the cells still marked are the marked cells that `order` does not contain, and
the free list holds the cells of `order` that are not marked, in the reverse of their order in
`order`. -/
theorem sweep_eq {Cell : Type*} [DecidableEq Cell] {order : List Cell} (hNodup : order.Nodup)
    (marked : Finset Cell) :
    sweep order marked = ⟨marked \ order.toFinset, (order.filter (· ∉ marked)).reverse⟩ :=
  sorry

/-- **Sweep frees exactly the unmarked cells.** If `order` lists every cell exactly once, then a
cell is on the free list after the sweep if and only if it was not marked. -/
theorem mem_sweep_free {Cell : Type*} [DecidableEq Cell] {order : List Cell}
    (hOrder : ∀ v, v ∈ order) (hNodup : order.Nodup) {marked : Finset Cell} {v : Cell} :
    v ∈ (sweep order marked).free ↔ v ∉ marked :=
  sorry

/-- **No cell is reclaimed twice.** If `order` has no duplicates, then the free list after the
sweep has no duplicates. -/
theorem sweep_free_nodup {Cell : Type*} [DecidableEq Cell] {order : List Cell}
    (hNodup : order.Nodup) (marked : Finset Cell) : (sweep order marked).free.Nodup :=
  sorry

/-- **Sweep clears every mark.** If `order` lists every cell, then no cell is marked after the
sweep. -/
theorem sweep_marked_eq_empty {Cell : Type*} [DecidableEq Cell] {order : List Cell}
    (hOrder : ∀ v, v ∈ order) (marked : Finset Cell) : (sweep order marked).marked = ∅ :=
  sorry

open scoped Classical in
/-- **The heap after reclaiming.** For a heap graph `H` and a list `free` of cells of `H`, the
heap after reclaiming `free` is the restriction of `H` to the cells that are not on `free`. Its
allocated addresses are the addresses of those cells, it has a pointer edge between two of them
exactly when `H` does, and its roots are the roots of `H` among them. -/
noncomputable def reclaim {Addr : Type*} (H : HeapGraph Addr)
    (free : List {a // a ∈ H.cells}) : HeapGraph Addr where
  cells := H.cells.filter fun a => ∃ ha : a ∈ H.cells, (⟨a, ha⟩ : {x // x ∈ H.cells}) ∉ free
  graph := ⟨fun u v => H.graph.Adj ⟨u.1, Finset.mem_of_mem_filter u.1 u.2⟩
    ⟨v.1, Finset.mem_of_mem_filter v.1 v.2⟩⟩
  roots := {v | (⟨v.1, Finset.mem_of_mem_filter v.1 v.2⟩ : {x // x ∈ H.cells}) ∈ H.roots}

/-- **Cells of the heap after reclaiming.** An address `a` is allocated in the heap after
reclaiming `free` if and only if `a` is allocated in `H` and its cell is not on `free`. -/
theorem mem_reclaim_cells {Addr : Type*} {H : HeapGraph Addr} {free : List {a // a ∈ H.cells}}
    {a : Addr} :
    a ∈ (reclaim H free).cells ↔ ∃ ha : a ∈ H.cells, (⟨a, ha⟩ : {x // x ∈ H.cells}) ∉ free :=
  sorry

/-- **Pointers of the heap after reclaiming.** In the heap after reclaiming `free`, an address
`a` points to an address `b` if and only if both are allocated there and `a` points to `b` in
`H`. -/
theorem pointsTo_reclaim_iff {Addr : Type*} {H : HeapGraph Addr}
    {free : List {a // a ∈ H.cells}} {a b : Addr} :
    (reclaim H free).PointsTo a b ↔
      a ∈ (reclaim H free).cells ∧ b ∈ (reclaim H free).cells ∧ H.PointsTo a b :=
  sorry

/-- **Roots of the heap after reclaiming.** An address is a root of the heap after reclaiming
`free` if and only if it is allocated there and is a root of `H`. -/
theorem isRoot_reclaim_iff {Addr : Type*} {H : HeapGraph Addr}
    {free : List {a // a ∈ H.cells}} {a : Addr} :
    (reclaim H free).IsRoot a ↔ a ∈ (reclaim H free).cells ∧ H.IsRoot a :=
  sorry

/-- **Reclaiming exactly the unreachable cells gives the observable heap.** If the cells on
`free` are exactly the cells of `H` that are not reachable, then the heap after reclaiming
`free` is the observable heap of `H`. -/
theorem reclaim_eq_observable {Addr : Type*} {H : HeapGraph Addr}
    {free : List {a // a ∈ H.cells}} (hfree : ∀ v, v ∈ free ↔ ¬ H.Reachable v) :
    reclaim H free = H.observable :=
  sorry

/-- **Reclaiming exactly the unreachable cells leaves the observable heap unchanged.** If the
cells on `free` are exactly the cells of `H` that are not reachable, then `H` and the heap after
reclaiming `free` are observationally equivalent and have the same observable heap. -/
theorem obsEquiv_reclaim {Addr : Type*} {H : HeapGraph Addr}
    {free : List {a // a ∈ H.cells}} (hfree : ∀ v, v ∈ free ↔ ¬ H.Reachable v) :
    H.ObsEquiv (reclaim H free) ∧ (reclaim H free).observable = H.observable :=
  sorry

/-- **Correctness of mark-sweep collection.** On a fixed finite heap `H` with decidable address
equality, root membership and pointer edges, let `order` list every allocated cell exactly once.
Run the mark phase from the roots with a stack (`stack = true`) or a queue (`stack = false`)
worklist, and then sweep the cells in the order of `order`. The mark phase ends within
`H.cells.card` steps. The sweep then reclaims exactly the cells that are not reachable from a
root, no cell remains marked, and the heap after reclaiming the free list is the observable heap
of `H`: its reachable cells, the pointers among them and its roots. -/
theorem mark_sweep_correct {Addr : Type*} (H : HeapGraph Addr) [DecidableEq Addr]
    [DecidablePred (· ∈ H.roots)] [DecidableRel H.graph.Adj] (order : List {a // a ∈ H.cells})
    (hOrder : ∀ v, v ∈ order) (hNodup : order.Nodup) (stack : Bool) :
    ∃ k ≤ H.cells.card,
      let s := (markStep H order stack)^[k] (markInitial H order)
      let r := sweep order s.marked
      s.work = [] ∧ (∀ v, v ∈ r.free ↔ ¬ H.Reachable v) ∧ r.marked = ∅ ∧
        reclaim H r.free = H.observable :=
  sorry

/-- **Collection without garbage.** If every cell of `H` is reachable, then the collection of
`mark_sweep_correct` reclaims no cell and leaves `H` unchanged. -/
theorem mark_sweep_of_forall_reachable {Addr : Type*} (H : HeapGraph Addr) [DecidableEq Addr]
    [DecidablePred (· ∈ H.roots)] [DecidableRel H.graph.Adj] (order : List {a // a ∈ H.cells})
    (hOrder : ∀ v, v ∈ order) (hNodup : order.Nodup) (stack : Bool)
    (hall : ∀ v : {a // a ∈ H.cells}, H.Reachable v) :
    ∃ k ≤ H.cells.card,
      let s := (markStep H order stack)^[k] (markInitial H order)
      let r := sweep order s.marked
      s.work = [] ∧ r.free = [] ∧ reclaim H r.free = H :=
  sorry

/-- **Collection without roots.** If `H` has no roots, then the collection of
`mark_sweep_correct` reclaims every cell and leaves a heap with no allocated addresses. -/
theorem mark_sweep_of_roots_eq_empty {Addr : Type*} (H : HeapGraph Addr) [DecidableEq Addr]
    [DecidablePred (· ∈ H.roots)] [DecidableRel H.graph.Adj] (order : List {a // a ∈ H.cells})
    (hOrder : ∀ v, v ∈ order) (hNodup : order.Nodup) (stack : Bool) (hroots : H.roots = ∅) :
    ∃ k ≤ H.cells.card,
      let s := (markStep H order stack)^[k] (markInitial H order)
      let r := sweep order s.marked
      s.work = [] ∧ (∀ v, v ∈ r.free) ∧ (reclaim H r.free).cells = ∅ :=
  sorry

end Cslib.GarbageCollection
