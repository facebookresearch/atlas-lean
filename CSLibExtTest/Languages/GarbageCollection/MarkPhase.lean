/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.GarbageCollection.MarkPhase
import Mathlib.Data.Fintype.Card

namespace Cslib.GarbageCollection.Tests

open Cslib.IMP Function Relation

-- Roots 0 and 1; 0 → 2 → 0, both 1 and 2 → 3, and self-loops at 3 and 4.
-- Thus 0–3 are reachable and 4 is not.
private def heapCells : Finset Nat := {0, 1, 2, 3, 4}

private abbrev heapEdge (a b : Nat) : Prop :=
  (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 3) ∨ (a = 2 ∧ (b = 0 ∨ b = 3)) ∨
    (a = 3 ∧ b = 3) ∨ (a = 4 ∧ b = 4)

private def heapPointers : Digraph ↥heapCells := ⟨fun a b => heapEdge a.val b.val⟩
private def heapRoots : Set ↥heapCells := {a | a.val = 0 ∨ a.val = 1}
private def heap : HeapGraph Nat := ⟨heapCells, heapPointers, heapRoots⟩
private abbrev Cell := {a // a ∈ heap.cells}

private theorem heap_cells : heap.cells = heapCells :=
  HeapGraph.mk_cells heapCells heapPointers heapRoots

private theorem heap_adj_iff (a b : Cell) : heap.graph.Adj a b ↔ heapEdge a.val b.val :=
  HeapGraph.mk_adj_iff heapCells heapPointers heapRoots a b

private theorem heap_root_iff (a : Cell) : a ∈ heap.roots ↔ a.val = 0 ∨ a.val = 1 :=
  HeapGraph.mem_roots_mk_iff heapCells heapPointers heapRoots a

private local instance : DecidableRel heap.graph.Adj := fun a b =>
  decidable_of_iff (heapEdge a.val b.val) (heap_adj_iff a b).symm

private local instance : DecidablePred (· ∈ heap.roots) := fun a =>
  decidable_of_iff (a.val = 0 ∨ a.val = 1) (heap_root_iff a).symm

private def a : Cell := ⟨0, heap_cells.symm ▸ (by decide : 0 ∈ heapCells)⟩
private def b : Cell := ⟨1, heap_cells.symm ▸ (by decide : 1 ∈ heapCells)⟩
private def c : Cell := ⟨2, heap_cells.symm ▸ (by decide : 2 ∈ heapCells)⟩
private def d : Cell := ⟨3, heap_cells.symm ▸ (by decide : 3 ∈ heapCells)⟩
private def e : Cell := ⟨4, heap_cells.symm ▸ (by decide : 4 ∈ heapCells)⟩
private def order : List Cell := [a, b, c, d, e]
private def rootsMarked : Finset Cell := {a, b}
private def firstMarks : Finset Cell := {a, b, c}
private def allMarks : Finset Cell := {a, b, c, d}

private theorem initial : markInitial heap order = ⟨rootsMarked, [a, b]⟩ := by
  have hr : order.filter (fun v => decide (v ∈ heap.roots)) = [a, b] := by decide
  have hm : ([a, b] : List Cell).toFinset = rootsMarked := by decide
  simp only [markInitial_eq, hr, hm]

-- Use the public transition rule. The hypotheses are checked on the concrete pointer data,
-- lists and finsets, without evaluating the collector itself.
private theorem expect_step (stack : Bool) (u : Cell) (todo fresh : List Cell)
    (marked nextMarked : Finset Cell)
    (hf : order.filter (fun v => decide (heap.graph.Adj u v ∧ v ∉ marked)) = fresh)
    (hm : marked ∪ fresh.toFinset = nextMarked) :
    markStep heap order stack ⟨marked, u :: todo⟩ =
      ⟨nextMarked, if stack then fresh ++ todo else todo ++ fresh⟩ := by
  simp only [markStep_cons, hf, hm]

private theorem first_step (stack : Bool) :
    markStep heap order stack ⟨rootsMarked, [a, b]⟩ =
      ⟨firstMarks, if stack then [c, b] else [b, c]⟩ := by
  cases stack <;> exact expect_step _ a [b] [c] _ _ (by decide) (by decide)

-- Stack: after 0, scan 2, 3, and then the other root 1. The edge back to 0,
-- the self-loop at 3, and the shared successor of 1 and 2 add no repeated work.
example : (markStep heap order true)^[4] (markInitial heap order) = ⟨allMarks, []⟩ := by
  simp only [iterate_succ_apply', iterate_zero_apply, initial, first_step, ite_true,
    List.cons_append, List.nil_append,
    expect_step true c [b] [d] firstMarks allMarks (by decide) (by decide),
    expect_step true d [b] [] allMarks allMarks (by decide) (by decide),
    expect_step true b [] [] allMarks allMarks (by decide) (by decide)]

-- Queue: after 0, scan 1, 2, and then 3. This time 1 discovers the shared successor.
example : (markStep heap order false)^[4] (markInitial heap order) = ⟨allMarks, []⟩ := by
  simp only [iterate_succ_apply', iterate_zero_apply, initial, first_step, Bool.false_eq_true,
    ite_false, List.cons_append, List.nil_append, List.append_nil,
    expect_step false b [c] [d] firstMarks allMarks (by decide) (by decide),
    expect_step false c [d] [] allMarks allMarks (by decide) (by decide),
    expect_step false d [] [] allMarks allMarks (by decide) (by decide)]

-- No roots, even though the allocated cells form a cycle.
private def rootlessCells : Finset Nat := {0, 1}
private def rootlessPointers : Digraph ↥rootlessCells := ⟨fun a b => a.val ≠ b.val⟩
private def rootless : HeapGraph Nat := ⟨rootlessCells, rootlessPointers, ∅⟩
private abbrev RootlessCell := {a // a ∈ rootless.cells}

private theorem rootless_cells : rootless.cells = rootlessCells :=
  HeapGraph.mk_cells rootlessCells rootlessPointers ∅

private local instance : DecidableRel rootless.graph.Adj := fun a b =>
  decidable_of_iff (a.val ≠ b.val)
    (HeapGraph.mk_adj_iff rootlessCells rootlessPointers ∅ a b).symm

private local instance : DecidablePred (· ∈ rootless.roots) := fun a =>
  decidable_of_iff False ((HeapGraph.mem_roots_mk_iff rootlessCells rootlessPointers ∅ a).symm)

private def rootlessOrder : List RootlessCell :=
  [⟨0, rootless_cells.symm ▸ (by decide : 0 ∈ rootlessCells)⟩,
   ⟨1, rootless_cells.symm ▸ (by decide : 1 ∈ rootlessCells)⟩]

example (stack : Bool) : markInitial rootless rootlessOrder = ⟨∅, []⟩ ∧
    markStep rootless rootlessOrder stack (markInitial rootless rootlessOrder) = ⟨∅, []⟩ := by
  have hr : rootlessOrder.filter (fun v => decide (v ∈ rootless.roots)) = [] := by decide
  have hInit : markInitial rootless rootlessOrder = ⟨∅, []⟩ := by
    simp only [markInitial_eq, hr, List.toFinset_nil]
  exact ⟨hInit, by rw [hInit, markStep_nil]⟩

-- Check independently that the unreachable self-loop cannot be entered from a root.
example : ¬ heap.Reachable e := by
  rw [HeapGraph.reachable_iff]
  rintro ⟨r, hr, path⟩
  have hRoot (x : Cell) (hx : x ∈ heap.roots) : x ≠ e := by
    intro h
    subst x
    exact (by decide : ¬ e ∈ heap.roots) hx
  have hEdge (x : Cell) (hx : heap.graph.Adj x e) : x = e := by
    apply Subtype.ext
    simpa [heapEdge, e] using (heap_adj_iff x e).mp hx
  have avoid {v : Cell} (p : ReflTransGen heap.graph.Adj r v) : v ≠ e := by
    induction p with
    | refl => exact hRoot r hr
    | tail _ edge ih =>
      intro he
      exact ih (hEdge _ (he ▸ edge))
  exact avoid path rfl

-- A client uses the correctness theorem together with a concrete two-edge pointer walk.
example (stack : Bool) : ∃ k ≤ heap.cells.card,
    let s := (markStep heap order stack)^[k] (markInitial heap order)
    s.work = [] ∧ d ∈ s.marked := by
  have hOrder (v : Cell) : v ∈ order := by
    have hv : v.val ∈ heapCells := heap_cells ▸ v.property
    simpa only [heapCells, Finset.mem_insert, Finset.mem_singleton, order, List.mem_cons,
      List.not_mem_nil, or_false, ← Subtype.val_inj, a, b, c, d, e] using hv
  have hNodup : order.Nodup := by decide
  have hRoot : a ∈ heap.roots := by decide
  have hac : heap.graph.Adj a c := by decide
  have hcd : heap.graph.Adj c d := by decide
  have hReachable : heap.Reachable d :=
    HeapGraph.reachable_iff.mpr ⟨a, hRoot, (ReflTransGen.single hac).tail hcd⟩
  obtain ⟨k, hk, hDone, hMarks⟩ := mark_phase_correct heap order hOrder hNodup stack
  exact ⟨k, hk, hDone, (hMarks d).mpr hReachable⟩

end Cslib.GarbageCollection.Tests
