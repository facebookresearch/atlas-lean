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
the roots. The sweep phase (`sweep`) then examines every cell, in any order that lists each
allocated cell exactly once, independently of the order in which the mark phase schedules cells:
it reclaims each unmarked cell onto the free list and clears the mark of each marked cell. The
heap after the collection (`reclaim`) is the restriction of the heap graph to the cells that are
not on the free list.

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
    sweep order marked = ⟨marked \ order.toFinset, (order.filter (· ∉ marked)).reverse⟩ := by
  have key : ∀ (l : List Cell) (s : SweepState Cell), l.Nodup →
      l.foldl sweepStep s =
        ⟨s.marked \ l.toFinset, (l.filter (· ∉ s.marked)).reverse ++ s.free⟩ := by
    intro l
    induction l with
    | nil =>
        intro s _
        cases s
        simp
    | cons c cs ih =>
        intro s hl
        obtain ⟨hc, hcs⟩ := List.nodup_cons.mp hl
        rw [List.foldl_cons, ih _ hcs, List.toFinset_cons]
        by_cases hm : c ∈ s.marked
        · have hstep : sweepStep s c = ⟨s.marked.erase c, s.free⟩ := ite_eq_left hm
          rw [hstep, List.filter_cons_of_neg (by simpa using hm)]
          dsimp only
          rw [Finset.sdiff_insert, Finset.erase_sdiff_comm]
          congr 3
          apply List.filter_congr
          intro x hx
          have hxc : x ≠ c := fun h => hc (h ▸ hx)
          simp [Finset.mem_erase, hxc]
        · have hstep : sweepStep s c = ⟨s.marked, c :: s.free⟩ := ite_eq_right hm
          rw [hstep, List.filter_cons_of_pos (by simpa using hm)]
          dsimp only
          rw [Finset.sdiff_insert_of_notMem hm, List.reverse_cons, List.append_assoc,
            List.singleton_append]
  rw [sweep, key order _ hNodup, List.append_nil]

/-- **Sweep frees exactly the unmarked cells.** If `order` lists every cell exactly once, then a
cell is on the free list after the sweep if and only if it was not marked. -/
theorem mem_sweep_free {Cell : Type*} [DecidableEq Cell] {order : List Cell}
    (hOrder : ∀ v, v ∈ order) (hNodup : order.Nodup) {marked : Finset Cell} {v : Cell} :
    v ∈ (sweep order marked).free ↔ v ∉ marked := by
  rw [sweep_eq hNodup]
  simp [hOrder v]

/-- **No cell is reclaimed twice.** If `order` has no duplicates, then the free list after the
sweep has no duplicates. -/
theorem sweep_free_nodup {Cell : Type*} [DecidableEq Cell] {order : List Cell}
    (hNodup : order.Nodup) (marked : Finset Cell) : (sweep order marked).free.Nodup := by
  rw [sweep_eq hNodup]
  exact List.nodup_reverse.mpr (hNodup.filter _)

/-- **Sweep clears every mark.** If `order` lists every cell, then no cell is marked after the
sweep. -/
theorem sweep_marked_eq_empty {Cell : Type*} [DecidableEq Cell] {order : List Cell}
    (hOrder : ∀ v, v ∈ order) (marked : Finset Cell) : (sweep order marked).marked = ∅ := by
  have key : ∀ (l : List Cell) (s : SweepState Cell),
      (l.foldl sweepStep s).marked = s.marked \ l.toFinset := by
    intro l
    induction l with
    | nil =>
        intro s
        simp
    | cons c cs ih =>
        intro s
        rw [List.foldl_cons, ih, List.toFinset_cons, Finset.sdiff_insert]
        by_cases hm : c ∈ s.marked
        · have hstep : sweepStep s c = ⟨s.marked.erase c, s.free⟩ := ite_eq_left hm
          rw [hstep]
          exact Finset.erase_sdiff_comm s.marked cs.toFinset c
        · have hstep : sweepStep s c = ⟨s.marked, c :: s.free⟩ := ite_eq_right hm
          rw [hstep]
          exact (Finset.erase_eq_of_notMem fun h => hm (Finset.mem_sdiff.mp h).1).symm
  rw [sweep, key, Finset.sdiff_eq_empty_iff_subset]
  intro x _
  exact List.mem_toFinset.mpr (hOrder x)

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
    a ∈ (reclaim H free).cells ↔ ∃ ha : a ∈ H.cells, (⟨a, ha⟩ : {x // x ∈ H.cells}) ∉ free := by
  classical
  unfold reclaim
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨-, h⟩
    exact h
  · rintro ⟨ha, h⟩
    exact ⟨ha, ha, h⟩

/-- **Pointers of the heap after reclaiming.** In the heap after reclaiming `free`, an address
`a` points to an address `b` if and only if both are allocated there and `a` points to `b` in
`H`. -/
theorem pointsTo_reclaim_iff {Addr : Type*} {H : HeapGraph Addr}
    {free : List {a // a ∈ H.cells}} {a b : Addr} :
    (reclaim H free).PointsTo a b ↔
      a ∈ (reclaim H free).cells ∧ b ∈ (reclaim H free).cells ∧ H.PointsTo a b := by
  classical
  constructor
  · rintro ⟨ha, hb, hadj⟩
    exact ⟨ha, hb, Finset.mem_of_mem_filter a ha, Finset.mem_of_mem_filter b hb, hadj⟩
  · rintro ⟨ha, hb, _, _, hadj⟩
    exact ⟨ha, hb, hadj⟩

/-- **Roots of the heap after reclaiming.** An address is a root of the heap after reclaiming
`free` if and only if it is allocated there and is a root of `H`. -/
theorem isRoot_reclaim_iff {Addr : Type*} {H : HeapGraph Addr}
    {free : List {a // a ∈ H.cells}} {a : Addr} :
    (reclaim H free).IsRoot a ↔ a ∈ (reclaim H free).cells ∧ H.IsRoot a := by
  classical
  constructor
  · rintro ⟨ha, hr⟩
    exact ⟨ha, Finset.mem_of_mem_filter a ha, hr⟩
  · rintro ⟨ha, _, hr⟩
    exact ⟨ha, hr⟩

/-- **Reclaiming exactly the unreachable cells gives the observable heap.** If the cells on
`free` are exactly the cells of `H` that are not reachable, then the heap after reclaiming
`free` is the observable heap of `H`. -/
theorem reclaim_eq_observable {Addr : Type*} {H : HeapGraph Addr}
    {free : List {a // a ∈ H.cells}} (hfree : ∀ v, v ∈ free ↔ ¬ H.Reachable v) :
    reclaim H free = H.observable := by
  have hcells : ∀ a, a ∈ (reclaim H free).cells ↔ H.ReachableAddr a := by
    intro a
    rw [mem_reclaim_cells]
    constructor
    · rintro ⟨ha, hna⟩
      exact ⟨ha, not_not.mp fun h => hna ((hfree _).mpr h)⟩
    · rintro ⟨ha, hr⟩
      exact ⟨ha, fun h => (hfree _).mp h hr⟩
  refine HeapGraph.ext_addr ?_ ?_ ?_
  · ext a
    exact (hcells a).trans HeapGraph.mem_reachableCells.symm
  · intro a b
    rw [pointsTo_reclaim_iff, HeapGraph.pointsTo_observable_iff, hcells, hcells]
    constructor
    · rintro ⟨ha, -, hab⟩
      exact ⟨ha, hab⟩
    · rintro ⟨ha, hab⟩
      exact ⟨ha, ha.pointsTo hab, hab⟩
  · intro a
    rw [isRoot_reclaim_iff, HeapGraph.isRoot_observable_iff, hcells]
    exact ⟨fun h => h.2, fun h => ⟨h.reachableAddr, h⟩⟩

/-- **Reclaiming exactly the unreachable cells leaves the observable heap unchanged.** If the
cells on `free` are exactly the cells of `H` that are not reachable, then `H` and the heap after
reclaiming `free` are observationally equivalent and have the same observable heap. -/
theorem obsEquiv_reclaim {Addr : Type*} {H : HeapGraph Addr}
    {free : List {a // a ∈ H.cells}} (hfree : ∀ v, v ∈ free ↔ ¬ H.Reachable v) :
    H.ObsEquiv (reclaim H free) ∧ (reclaim H free).observable = H.observable := by
  rw [reclaim_eq_observable hfree]
  exact ⟨HeapGraph.obsEquiv_observable H, HeapGraph.observable_observable H⟩

/-- **Correctness of mark-sweep collection.** On a fixed finite heap `H` with decidable address
equality, root membership and pointer edges, let `order` and `sweepOrder` each list every
allocated cell exactly once. Run the mark phase from the roots with a stack (`stack = true`) or a
queue (`stack = false`) worklist that schedules cells by `order`, and then sweep the cells in the
order of `sweepOrder`, which need not be `order`. The mark phase ends within `H.cells.card`
steps. The sweep then reclaims exactly the cells that are not reachable from a root, no cell
remains marked, and the heap after reclaiming the free list is the observable heap of `H`: its
reachable cells, the pointers among them and its roots. -/
theorem mark_sweep_correct {Addr : Type*} (H : HeapGraph Addr) [DecidableEq Addr]
    [DecidablePred (· ∈ H.roots)] [DecidableRel H.graph.Adj] (order : List {a // a ∈ H.cells})
    (hOrder : ∀ v, v ∈ order) (hNodup : order.Nodup) (stack : Bool)
    (sweepOrder : List {a // a ∈ H.cells}) (hSweep : ∀ v, v ∈ sweepOrder)
    (hSweepNodup : sweepOrder.Nodup) :
    ∃ k ≤ H.cells.card,
      let s := (markStep H order stack)^[k] (markInitial H order)
      let r := sweep sweepOrder s.marked
      s.work = [] ∧ (∀ v, v ∈ r.free ↔ ¬ H.Reachable v) ∧ r.marked = ∅ ∧
        reclaim H r.free = H.observable := by
  obtain ⟨k, hk, hwork, hmarks⟩ := mark_phase_correct H order hOrder hNodup stack
  have hfree := fun v => (mem_sweep_free hSweep hSweepNodup).trans (not_congr (hmarks v))
  exact ⟨k, hk, hwork, hfree, sweep_marked_eq_empty hSweep _, reclaim_eq_observable hfree⟩

/-- **Collection without garbage.** If every cell of `H` is reachable, then the collection of
`mark_sweep_correct` reclaims no cell and leaves `H` unchanged. -/
theorem mark_sweep_of_forall_reachable {Addr : Type*} (H : HeapGraph Addr) [DecidableEq Addr]
    [DecidablePred (· ∈ H.roots)] [DecidableRel H.graph.Adj] (order : List {a // a ∈ H.cells})
    (hOrder : ∀ v, v ∈ order) (hNodup : order.Nodup) (stack : Bool)
    (sweepOrder : List {a // a ∈ H.cells}) (hSweep : ∀ v, v ∈ sweepOrder)
    (hSweepNodup : sweepOrder.Nodup) (hall : ∀ v : {a // a ∈ H.cells}, H.Reachable v) :
    ∃ k ≤ H.cells.card,
      let s := (markStep H order stack)^[k] (markInitial H order)
      let r := sweep sweepOrder s.marked
      s.work = [] ∧ r.free = [] ∧ reclaim H r.free = H := by
  obtain ⟨k, hk, hwork, hfree, -, hheap⟩ :=
    mark_sweep_correct H order hOrder hNodup stack sweepOrder hSweep hSweepNodup
  exact ⟨k, hk, hwork, List.eq_nil_iff_forall_not_mem.mpr fun v hv => (hfree v).mp hv (hall v),
    hheap.trans (HeapGraph.observable_eq_self_iff.mpr hall)⟩

/-- **Collection without roots.** If `H` has no roots, then the collection of
`mark_sweep_correct` reclaims every cell and leaves a heap with no allocated addresses. -/
theorem mark_sweep_of_roots_eq_empty {Addr : Type*} (H : HeapGraph Addr) [DecidableEq Addr]
    [DecidablePred (· ∈ H.roots)] [DecidableRel H.graph.Adj] (order : List {a // a ∈ H.cells})
    (hOrder : ∀ v, v ∈ order) (hNodup : order.Nodup) (stack : Bool)
    (sweepOrder : List {a // a ∈ H.cells}) (hSweep : ∀ v, v ∈ sweepOrder)
    (hSweepNodup : sweepOrder.Nodup) (hroots : H.roots = ∅) :
    ∃ k ≤ H.cells.card,
      let s := (markStep H order stack)^[k] (markInitial H order)
      let r := sweep sweepOrder s.marked
      s.work = [] ∧ (∀ v, v ∈ r.free) ∧ (reclaim H r.free).cells = ∅ := by
  obtain ⟨k, hk, hwork, hfree, -, hheap⟩ :=
    mark_sweep_correct H order hOrder hNodup stack sweepOrder hSweep hSweepNodup
  exact ⟨k, hk, hwork,
    fun v => (hfree v).mpr (HeapGraph.not_reachable_of_roots_eq_empty hroots v),
    (congrArg HeapGraph.cells hheap).trans
      (HeapGraph.observable_cells_eq_empty_of_roots_eq_empty hroots)⟩

end Cslib.GarbageCollection
