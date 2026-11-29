/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.IMP.HeapGraph
public import Mathlib.Data.Finset.Card
public import Mathlib.Logic.Function.Iterate

import Mathlib.Data.Fintype.Card

/-!
# Correctness of the mark phase

On a fixed finite heap with decidable address equality, root membership and pointer edges, a
complete, duplicate-free enumeration of the allocated cells supplies the order in which all roots
and fresh successors enter the worklist. The collector starts by marking and scheduling all roots.
Each step removes the head of the worklist, marks its previously unmarked successors, and
schedules them at the front (stack) or back (queue). The worklist empties in at most as many steps
as there are allocated cells, and exactly the cells reachable by a finite pointer walk from a root
are then marked. Empty heaps and heaps without roots stop immediately. Sweeping and concurrent
mutation are not modeled.

## References

* Paul R. Wilson, *Uniprocessor garbage collection techniques*, in *Memory Management (IWMM 92)*,
  Lecture Notes in Computer Science 637, Springer, 1992, pp. 1–42. See §§1 and 2.2 of the
  [extended version](https://www.cs.cmu.edu/~fp/courses/15411-f14/misc/wilson94-gc.pdf) for
  reachability from roots and tracing with a depth-first or breadth-first worklist.
-/

public section

namespace Cslib.GarbageCollection

open Cslib.IMP Function Relation

/-- **Mark-phase state.** `marked` records discoveries and the head of `work` is the next cell
to scan. In runs starting from `markInitial`, every pending cell is marked; an arbitrary
state need not satisfy that invariant. -/
structure MarkState (Cell : Type*) where
  /-- The cells marked so far. -/
  marked : Finset Cell
  /-- The pending cells, with the next cell first. -/
  work : List Cell

variable {Addr : Type*} (H : HeapGraph Addr)

local notation "Cell" => {a // a ∈ H.cells}

/-- **Initialize the mark phase.** Mark and schedule the roots that occur in `order`, in the
order given by that list. If `order` enumerates all allocated cells without duplicates, every
root is marked and is scheduled exactly once. -/
def markInitial [DecidableEq Addr] [DecidablePred (· ∈ H.roots)]
    (order : List Cell) : MarkState Cell :=
  let roots := order.filter fun v => decide (v ∈ H.roots)
  ⟨roots.toFinset, roots⟩

/-- **One step of the mark phase.** If `work` is nonempty, remove its head. Mark each
previously unmarked successor that occurs in `order`, and add the resulting list in that order
before the remaining work if `stack = true` or after it if `stack = false`. A complete,
duplicate-free `order` schedules every unmarked successor exactly once. If `work` is empty,
leave the state unchanged. -/
def markStep [DecidableEq Addr] [DecidableRel H.graph.Adj]
    (order : List Cell) (stack : Bool) (s : MarkState Cell) : MarkState Cell :=
  match s.work with
  | [] => s
  | u :: todo =>
    let fresh := order.filter fun v => decide (H.graph.Adj u v ∧ v ∉ s.marked)
    ⟨s.marked ∪ fresh.toFinset, if stack then fresh ++ todo else todo ++ fresh⟩

/- Computation rule at initialization, also when there are no roots. -/
theorem markInitial_eq [DecidableEq Addr] [DecidablePred (· ∈ H.roots)] (order : List Cell) :
    markInitial H order =
      let roots := order.filter fun v => decide (v ∈ H.roots)
      ⟨roots.toFinset, roots⟩ := by
  rw [markInitial]

/- Computation rule for an empty worklist. -/
theorem markStep_nil [DecidableEq Addr] [DecidableRel H.graph.Adj]
    (order : List Cell) (stack : Bool) (marked : Finset Cell) :
    markStep H order stack ⟨marked, []⟩ = ⟨marked, []⟩ := by
  rw [markStep]

/- Computation rule for a nonempty worklist. -/
theorem markStep_cons [DecidableEq Addr] [DecidableRel H.graph.Adj]
    (order : List Cell) (stack : Bool) (marked : Finset Cell) (u : Cell) (todo : List Cell) :
    markStep H order stack ⟨marked, u :: todo⟩ =
      let fresh := order.filter fun v => decide (H.graph.Adj u v ∧ v ∉ marked)
      ⟨marked ∪ fresh.toFinset, if stack then fresh ++ todo else todo ++ fresh⟩ := by
  rw [markStep]

private structure Invariant (s : MarkState Cell) : Prop where
  roots_marked : ∀ v ∈ H.roots, v ∈ s.marked
  sound : ∀ v ∈ s.marked, H.Reachable v
  pending_marked : ∀ v ∈ s.work, v ∈ s.marked
  pending_nodup : s.work.Nodup
  scanned_closed : ∀ u ∈ s.marked, u ∉ s.work → ∀ v, H.graph.Adj u v → v ∈ s.marked

variable [DecidableEq Addr] {order : List ↥H.cells}

private theorem initial_invariant [DecidablePred (· ∈ H.roots)]
    (hOrder : ∀ v, v ∈ order) (hNodup : order.Nodup) : Invariant H (markInitial H order) := by
  rw [markInitial_eq]
  refine ⟨?_, ?_, ?_, hNodup.filter _, ?_⟩
  · intro v hv
    simpa [hOrder v] using hv
  · intro v hv
    have hr : v ∈ H.roots := by simpa [hOrder v] using hv
    exact HeapGraph.reachable_iff.mpr ⟨v, hr, .refl⟩
  · intro v hv
    exact List.mem_toFinset.mpr hv
  · intro u hu hnot
    exact (hnot (List.mem_toFinset.mp hu)).elim

-- Unmarked cells plus pending cells are exactly the cells not yet scanned.
private def remaining (s : MarkState Cell) : Nat := H.cells.card - s.marked.card + s.work.length

omit [DecidableEq Addr] in
private theorem marked_card_le (s : MarkState Cell) : s.marked.card ≤ H.cells.card := by
  simpa only [Fintype.card_coe] using Finset.card_le_univ s.marked

private theorem advance [DecidableRel H.graph.Adj]
    (hOrder : ∀ v, v ∈ order) (hNodup : order.Nodup) (stack : Bool)
    (s : MarkState Cell) (hs : Invariant H s) (hw : s.work ≠ []) :
    Invariant H (markStep H order stack s) ∧
      remaining H (markStep H order stack s) + 1 = remaining H s := by
  obtain ⟨marked, work⟩ := s
  cases work with
  | nil => exact (hw rfl).elim
  | cons u todo =>
    rw [markStep_cons]
    let fresh := order.filter fun v => decide (H.graph.Adj u v ∧ v ∉ marked)
    let pending := if stack then fresh ++ todo else todo ++ fresh
    change Invariant H ⟨marked ∪ fresh.toFinset, pending⟩ ∧
      remaining H ⟨marked ∪ fresh.toFinset, pending⟩ + 1 = remaining H ⟨marked, u :: todo⟩
    have hFresh (v : Cell) : v ∈ fresh ↔ H.graph.Adj u v ∧ v ∉ marked := by
      simp [fresh, hOrder v]
    have hPending (v : Cell) : v ∈ pending ↔ v ∈ todo ∨ v ∈ fresh := by
      cases stack <;> simp [pending, or_comm]
    have hu : u ∈ marked := hs.pending_marked u (List.mem_cons_self ..)
    have hTodo (v : Cell) (hv : v ∈ todo) : v ∈ marked :=
      hs.pending_marked v (List.mem_cons_of_mem _ hv)
    have hFreshNodup : fresh.Nodup := hNodup.filter _
    have hTodoNodup : todo.Nodup := (List.nodup_cons.mp hs.pending_nodup).2
    have hDisjoint : Disjoint marked fresh.toFinset := by
      refine Finset.disjoint_left.mpr fun v hv hv' => ?_
      exact ((hFresh v).mp (List.mem_toFinset.mp hv')).2 hv
    constructor
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro v hv
        exact Finset.mem_union_left _ (hs.roots_marked v hv)
      · intro v hv
        rcases Finset.mem_union.mp hv with hv | hv
        · exact hs.sound v hv
        · obtain ⟨r, hr, hp⟩ := HeapGraph.reachable_iff.mp (hs.sound u hu)
          exact HeapGraph.reachable_iff.mpr
            ⟨r, hr, hp.tail ((hFresh v).mp (List.mem_toFinset.mp hv)).1⟩
      · intro v hv
        rcases (hPending v).mp hv with hv | hv
        · exact Finset.mem_union_left _ (hTodo v hv)
        · exact Finset.mem_union_right _ (List.mem_toFinset.mpr hv)
      · cases stack
        · refine List.nodup_append.mpr ⟨hTodoNodup, hFreshNodup, ?_⟩
          intro v hv v' hv' heq
          subst v'
          exact ((hFresh v).mp hv').2 (hTodo v hv)
        · refine List.nodup_append.mpr ⟨hFreshNodup, hTodoNodup, ?_⟩
          intro v hv v' hv' heq
          subst v'
          exact ((hFresh v).mp hv).2 (hTodo v hv')
      · intro w hw' hn v hv
        rcases Finset.mem_union.mp hw' with hm | hf
        · have hNotTodo : w ∉ todo := fun h => hn ((hPending w).mpr (Or.inl h))
          by_cases hwu : w = u
          · subst w
            by_cases hMarked : v ∈ marked
            · exact Finset.mem_union_left _ hMarked
            · exact Finset.mem_union_right _ (List.mem_toFinset.mpr ((hFresh v).mpr ⟨hv, hMarked⟩))
          · exact Finset.mem_union_left _
              (hs.scanned_closed w hm (by simpa [hwu] using hNotTodo) v hv)
        · exact (hn ((hPending w).mpr (Or.inr (List.mem_toFinset.mp hf)))).elim
    · have hCard := marked_card_le H ⟨marked ∪ fresh.toFinset, pending⟩
      change (marked ∪ fresh.toFinset).card ≤ H.cells.card at hCard
      have hUnion : (marked ∪ fresh.toFinset).card = marked.card + fresh.length := by
        rw [Finset.card_union_of_disjoint hDisjoint, List.toFinset_card_of_nodup hFreshNodup]
      have hLen : pending.length = todo.length + fresh.length := by
        cases stack <;> simp [pending, Nat.add_comm]
      simp only [remaining, List.length_cons, hUnion, hLen] at *
      omega

private theorem exists_work_nil [DecidableRel H.graph.Adj]
    (hOrder : ∀ v, v ∈ order) (hNodup : order.Nodup) (stack : Bool)
    (s : MarkState Cell) (hs : Invariant H s) (n : Nat) (hn : remaining H s ≤ n) :
    ∃ k ≤ n, ((markStep H order stack)^[k] s).work = [] ∧
      Invariant H ((markStep H order stack)^[k] s) := by
  induction n generalizing s with
  | zero =>
    refine ⟨0, le_rfl, ?_, hs⟩
    apply List.length_eq_zero_iff.mp
    simpa [remaining] using (show s.work.length = 0 by unfold remaining at hn; omega)
  | succ n ih =>
    by_cases hw : s.work = []
    · exact ⟨0, Nat.zero_le _, hw, hs⟩
    obtain ⟨hs', hremaining⟩ := advance H hOrder hNodup stack s hs hw
    obtain ⟨k, hk, hDone, hInv⟩ := ih _ hs' (by omega)
    exact ⟨k + 1, Nat.succ_le_succ hk, by rwa [iterate_succ_apply],
      by rwa [iterate_succ_apply]⟩

/-- **Correctness of the mark phase.** On a fixed finite heap `H` with decidable address
 equality, root membership and pointer edges, let `order` enumerate all allocated cells without
 duplicates. Starting from no marks, mark and schedule all roots. On each removal from the
 worklist, mark and schedule all previously unmarked successors: at the front for a stack
 (`stack = true`), at the back for a queue (`stack = false`). Within `H.cells.card` steps the
 worklist is empty and a cell is marked if and only if a directed walk from some root reaches
 it, including a walk of length zero. If there are no roots (in particular if there are no
 allocated cells), no steps are needed and no cells are marked. See Wilson, *Uniprocessor
 Garbage Collection Techniques*, extended version, §§1 and 2.2. -/
theorem mark_phase_correct [DecidablePred (· ∈ H.roots)] [DecidableRel H.graph.Adj]
    (order : List Cell) (hOrder : ∀ v, v ∈ order) (hNodup : order.Nodup) (stack : Bool) :
    ∃ k ≤ H.cells.card,
      let s := (markStep H order stack)^[k] (markInitial H order)
      s.work = [] ∧ ∀ v, v ∈ s.marked ↔ H.Reachable v := by
  have hInitial : remaining H (markInitial H order) = H.cells.card := by
    rw [markInitial_eq]
    let roots := order.filter fun v => decide (v ∈ H.roots)
    have hRootNodup : roots.Nodup := hNodup.filter _
    have hCard := marked_card_le H ⟨roots.toFinset, roots⟩
    change roots.toFinset.card ≤ H.cells.card at hCard
    change H.cells.card - roots.toFinset.card + roots.length = H.cells.card
    rw [List.toFinset_card_of_nodup hRootNodup] at hCard ⊢
    exact Nat.sub_add_cancel hCard
  obtain ⟨k, hk, hDone, hInv⟩ :=
    exists_work_nil H hOrder hNodup stack (markInitial H order)
      (initial_invariant H hOrder hNodup) H.cells.card hInitial.le
  refine ⟨k, hk, hDone, fun v => ⟨hInv.sound v, ?_⟩⟩
  intro hv
  obtain ⟨r, hr, path⟩ := HeapGraph.reachable_iff.mp hv
  clear hv
  induction path with
  | refl => exact hInv.roots_marked r hr
  | tail _ edge ih => exact hInv.scanned_closed _ ih (by rw [hDone]; simp) _ edge

end Cslib.GarbageCollection
