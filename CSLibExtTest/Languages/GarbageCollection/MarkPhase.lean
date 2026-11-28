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
private def heap : HeapGraph Nat where
  cells := {0, 1, 2, 3, 4}
  graph.Adj a b :=
    (a.val = 0 ∧ b.val = 2) ∨ (a.val = 1 ∧ b.val = 3) ∨
    (a.val = 2 ∧ (b.val = 0 ∨ b.val = 3)) ∨ (a.val = 3 ∧ b.val = 3) ∨
    (a.val = 4 ∧ b.val = 4)
  roots := {a | a.val = 0 ∨ a.val = 1}

private abbrev Cell := {a // a ∈ heap.cells}

private local instance : DecidableRel heap.graph.Adj := fun a b => by
  change Decidable ((a.val = 0 ∧ b.val = 2) ∨ (a.val = 1 ∧ b.val = 3) ∨
    (a.val = 2 ∧ (b.val = 0 ∨ b.val = 3)) ∨ (a.val = 3 ∧ b.val = 3) ∨
    (a.val = 4 ∧ b.val = 4))
  infer_instance

private local instance : DecidablePred (· ∈ heap.roots) := fun a => by
  change Decidable (a.val = 0 ∨ a.val = 1)
  infer_instance

private def a : Cell := ⟨0, by decide⟩
private def b : Cell := ⟨1, by decide⟩
private def c : Cell := ⟨2, by decide⟩
private def d : Cell := ⟨3, by decide⟩
private def e : Cell := ⟨4, by decide⟩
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
private def rootless : HeapGraph Nat where
  cells := {0, 1}
  graph.Adj a b := a.val ≠ b.val
  roots := ∅

private abbrev RootlessCell := {a // a ∈ rootless.cells}

private local instance : DecidableRel rootless.graph.Adj := fun a b => by
  change Decidable (a.val ≠ b.val)
  infer_instance

private local instance : DecidablePred (· ∈ rootless.roots) := fun a => by
  change Decidable (a ∈ (∅ : Set RootlessCell))
  infer_instance

private def rootlessOrder : List RootlessCell := [⟨0, by decide⟩, ⟨1, by decide⟩]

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
  have hRoot : ∀ x, x ∈ heap.roots → x ≠ e := by decide
  have hEdge : ∀ x, heap.graph.Adj x e → x = e := by decide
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
  have hOrder : ∀ v, v ∈ order := by decide
  have hNodup : order.Nodup := by decide
  have hRoot : a ∈ heap.roots := by decide
  have hac : heap.graph.Adj a c := by decide
  have hcd : heap.graph.Adj c d := by decide
  have hReachable : heap.Reachable d :=
    HeapGraph.reachable_iff.mpr ⟨a, hRoot, (ReflTransGen.single hac).tail hcd⟩
  obtain ⟨k, hk, hDone, hMarks⟩ := mark_phase_correct heap order hOrder hNodup stack
  exact ⟨k, hk, hDone, (hMarks d).mpr hReachable⟩

end Cslib.GarbageCollection.Tests
