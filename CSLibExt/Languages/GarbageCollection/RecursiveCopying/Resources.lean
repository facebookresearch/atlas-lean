/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Languages.GarbageCollection.RecursiveCopying.Copy

/-!
# Fuel and allocation bounds for recursive copying

`copy_complete` constructs a successful run when fuel exceeds the represented tree depth and
the destination is free from `next` onwards, with `mark ≤ next`. The allocation increase is
bounded by the unfolded tree cell count, which can exceed the number of distinct source cells.
`copy_complete_preserves` combines this bound with tree preservation and the destination frame.
These are unbounded-heap results; finite RAM, integer arithmetic and machine-stack bounds are
not included.
-/

@[expose] public section

namespace Cslib.GarbageCollection.RecursiveCopying

/-- The maximum number of cons cells on a root-to-atom path. -/
def Value.depth : Value → Nat
  | .atom _ => 0
  | .cons x y => max x.depth y.depth + 1

/-- The cons-cell count of the unfolded tree, counting repeated shared subtrees. -/
def Value.cells : Value → Nat
  | .atom _ => 0
  | .cons x y => x.cells + y.cells + 1

/-- All addresses at or above the allocation frontier are free. -/
def FreshFrom (h : Heap) (next : Nat) : Prop :=
  ∀ a, next ≤ a → h a = none

/-- Allocating at a fresh frontier leaves every higher address free. -/
theorem freshFrom_write {h : Heap} {next : Nat} (fresh : FreshFrom h next) (c : Cell) :
    FreshFrom (write h next c) (next + 1) := by
  intro a ha
  have ne : a ≠ next := by omega
  simp [write, ne, fresh a (by omega)]

/-- Sufficient fuel and an unbounded fresh destination guarantee successful
copying. Allocations are bounded by unfolded tree size, not source DAG size.
This theorem does not yet bound finite RAM, physical staging or the machine stack. -/
theorem copy_complete {src : Heap} {p : Ptr} {v : Value} (hv : Represents src p v)
    {mark next fuel : Nat} {h : Heap} (fresh : FreshFrom h next) (hn : mark ≤ next)
    (hf : v.depth < fuel) :
    ∃ r, copy src mark fuel h next p = some r ∧
      next ≤ r.next ∧ r.next ≤ next + v.cells ∧ FreshFrom r.heap r.next := by
  induction hv generalizing h next fuel with
  | atom s =>
    cases fuel with
    | zero => simp [Value.depth] at hf
    | succ fuel => exact ⟨⟨h, next, .atom s⟩, rfl, Nat.le_refl _, by simp [Value.cells], fresh⟩
  | @cons a p q x y hc hp hq ihp ihq =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      by_cases ha : a < mark
      · refine ⟨⟨h, next, .cell a⟩, ?_, Nat.le_refl _, ?_, fresh⟩
        · simp [copy, ha]
        · change next ≤ next + (Value.cons x y).cells
          omega
      · have hfx : x.depth < fuel := by
          have hm := Nat.le_max_left x.depth y.depth
          simp only [Value.depth] at hf
          omega
        have hfy : y.depth < fuel := by
          have hm := Nat.le_max_right x.depth y.depth
          simp only [Value.depth] at hf
          omega
        obtain ⟨rp, runp, hnp, hbp, freshp⟩ := ihp fresh hn hfx
        obtain ⟨rq, runq, hnq, hbq, freshq⟩ := ihq freshp (by omega) hfy
        have guard : rq.heap rq.next = none ∧ mark ≤ rq.next :=
          ⟨freshq _ (Nat.le_refl _), by omega⟩
        refine ⟨⟨write rq.heap rq.next (rp.root, rq.root), rq.next + 1, .cell rq.next⟩,
          ?_, ?_, ?_, freshFrom_write freshq _⟩
        · simp [copy, ha, hc, runp, runq, guard]
        · change next ≤ rq.next + 1
          omega
        · change rq.next + 1 ≤ next + (Value.cons x y).cells
          simp only [Value.cells]
          omega

/-- Sufficient depth fuel and fresh unbounded space give a successful copying run that preserves
both the represented tree and the destination frame. Old cells must only point to old objects,
and the initial destination must agree with the source below `mark`. The allocation increase is
at most the unfolded tree cell count. -/
theorem copy_complete_preserves {src h : Heap} {p : Ptr} {v : Value}
    {mark next fuel : Nat} (hv : Represents src p v) (closed : OldClosed src mark)
    (agree : OldAgree src h mark) (fresh : FreshFrom h next) (hn : mark ≤ next)
    (hf : v.depth < fuel) :
    ∃ r, copy src mark fuel h next p = some r ∧ Represents r.heap r.root v ∧
      next ≤ r.next ∧ r.next ≤ next + v.cells ∧ FreshFrom r.heap r.next ∧
      Extends h r.heap ∧ (∀ a, a < mark → r.heap a = h a) := by
  obtain ⟨r, run, hlo, hhi, hfree⟩ := copy_complete hv fresh hn hf
  obtain ⟨hext, hold⟩ := collect_frame (copy_collect run)
  exact ⟨r, run, copy_preserves closed run agree hv, hlo, hhi, hfree, hext, hold⟩

end Cslib.GarbageCollection.RecursiveCopying
