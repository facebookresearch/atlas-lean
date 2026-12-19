/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.SeparationLogic.SymbolicHeaps

/-! # Symbolic heap satisfaction and dangling-end checks -/

namespace Cslib.SymbolicHeaps.Tests

open Cslib.IMP

private def store : State := fun x => if x = 0 then 1 else 3
private def oneCell (a b : Nat) : Heap := Finmap.singleton a b
private def twoCells : Heap := oneCell 1 2 ∪ oneCell 2 3

private theorem lastCell : listSegmentLength 1 2 3 store (oneCell 2 3) := by
  refine ⟨by decide, 3, oneCell 2 3, ∅, Heap.disjoint_empty_right _, ?_,
    ⟨by decide, rfl⟩, rfl, rfl⟩
  exact Finmap.union_empty.symm

private theorem twoSegment : listSegmentLength 2 1 3 store twoCells := by
  refine ⟨by decide, 2, oneCell 1 2, oneCell 2 3, ?_, rfl, ⟨by decide, rfl⟩, lastCell⟩
  exact Heap.disjoint_singleton_left.mpr (by simp [oneCell, Finmap.mem_singleton])

example : listSegmentLength 0 3 3 store ∅ := ⟨rfl, rfl⟩

example : listSegment 1 3 store twoCells := ⟨2, twoSegment⟩

-- Null is a permitted stored value but never an allocated source.
example : cell 1 0 store (oneCell 1 0) := ⟨by decide, rfl⟩
example (h : Heap) : ¬ cell 0 1 store h := fun hh => hh.1 rfl

-- A nonempty self-loop is not a segment from 1 to 1.
example : ¬ listSegment 1 1 store (oneCell 1 1) := by
  intro h
  exact (listSegment_end_not_allocated h) (by simp [oneCell, Finmap.mem_singleton])

-- The path 1 → 2 → 3 still exists, but allocating its endpoint violates the exact footprint.
example : ¬ listSegment 1 3 store (oneCell 3 0 ∪ twoCells) := by
  intro h
  exact (listSegment_end_not_allocated h) (Finmap.mem_union.mpr
    (Or.inl (by simp [oneCell, Finmap.mem_singleton])))

private def sample : SymbolicHeap := ⟨[.ne (.var 0) .nil], [.segment (.var 0) (.var 1)]⟩
private def falsePure : SymbolicHeap := ⟨[.eq (.var 0) .nil], sample.spatial⟩

private theorem sample_holds : sample.denote store twoCells := by
  refine ⟨?_, ?_, ?_⟩
  · simp [sample, PureAtom.HoldsAt, Expr.eval, store]
  · simp [twoCells, oneCell, Finmap.mem_union, Finmap.mem_singleton]
  · simpa [sample, spatialDenote, SpatialAtom.denote, Expr.eval, store, HAssertion.star_emp]
      using (show listSegment 1 3 store twoCells from ⟨2, twoSegment⟩)

example : ValidEntailment sample sample := HAssertion.entails_refl _

example : ¬ ValidEntailment sample falsePure := by
  intro h
  have hbad : falsePure.denote store twoCells := h sample_holds
  have hp := hbad.1 (.eq (.var 0) .nil) (by simp [falsePure])
  simpa [PureAtom.HoldsAt, Expr.eval, store] using hp

private def cycleHeap : Heap := twoCells ∪ oneCell 3 1

private def framed : SymbolicHeap :=
  ⟨[], [.segment (.var 0) (.var 1), .pointsTo (.var 1) (.var 0)]⟩

-- At the same stack, the frame may allocate the segment end and point back to its start.
example : framed.denote store cycleHeap := by
  have hd : Heap.Disjoint twoCells (oneCell 3 1) :=
    ((Heap.disjoint_singleton_left (a := 3) (v := 1) (h := twoCells)).mpr
      (by simp [twoCells, oneCell, Finmap.mem_union, Finmap.mem_singleton])).symm
  have split : HAssertion.star (listSegment 1 3) (cell 3 1) store cycleHeap :=
    ⟨twoCells, oneCell 3 1, hd, rfl, ⟨2, twoSegment⟩, ⟨by decide, rfl⟩⟩
  refine ⟨by simp [framed], ?_, ?_⟩
  · simp [cycleHeap, twoCells, oneCell, Finmap.mem_union, Finmap.mem_singleton]
  · simpa [framed, spatialDenote, SpatialAtom.denote, Expr.eval, store, HAssertion.star_emp]
      using split

-- That same heap cannot satisfy the bare segment.
example : ¬ listSegment 1 3 store cycleHeap := by
  intro h
  exact listSegment_end_not_allocated h (Finmap.mem_union.mpr
    (Or.inr (by simp [oneCell, Finmap.mem_singleton])))

private def extraHeap : Heap := twoCells ∪ oneCell 4 0

-- The endpoint is still dangling, but the unrelated allocated cell is not in the path.
example : ¬ listSegment 1 3 store extraHeap := by
  have inFirst : 1 ∈ oneCell 1 2 := by simp [oneCell, Finmap.mem_singleton]
  have inSecond : 2 ∈ oneCell 2 3 := by simp [oneCell, Finmap.mem_singleton]
  have notFirst : 2 ∉ oneCell 1 2 := by simp [oneCell, Finmap.mem_singleton]
  have h12 : extraHeap.lookup 1 = some 2 := by
    have h₁ : 1 ∈ twoCells := Finmap.mem_union.mpr (Or.inl inFirst)
    rw [extraHeap, Finmap.lookup_union_left h₁, twoCells, Finmap.lookup_union_left inFirst] <;>
      exact Finmap.lookup_singleton_eq
  have h23 : extraHeap.lookup 2 = some 3 := by
    have h₂ : 2 ∈ twoCells := Finmap.mem_union.mpr (Or.inr inSecond)
    rw [extraHeap, Finmap.lookup_union_left h₂, twoCells, Finmap.lookup_union_right notFirst] <;>
      exact Finmap.lookup_singleton_eq
  have h₄ : 4 ∈ extraHeap := Finmap.mem_union.mpr (Or.inr (by simp [oneCell, Finmap.mem_singleton]))
  rintro ⟨n, hseg⟩
  obtain ⟨trace, _, hend, _, hwalk, hmem, hnot⟩ := listSegmentLength_path hseg
  cases trace with
  | nil =>
    have absurdEnd : (1 : Nat) = 3 := hend
    cases absurdEnd
  | cons v trace =>
    have hv : v = 2 := Option.some.inj (hwalk.1.symm.trans h12)
    subst v
    cases trace with
    | nil =>
      have absurdEnd : (2 : Nat) = 3 := hend
      cases absurdEnd
    | cons v trace =>
      have hv : v = 3 := Option.some.inj (hwalk.2.1.symm.trans h23)
      subst v
      cases trace with
      | nil =>
        have h := (hmem 4).2 (Or.inl h₄)
        simp at h
      | cons v _ =>
        exact hnot (Finmap.mem_of_lookup_eq_some hwalk.2.2.1)

end Cslib.SymbolicHeaps.Tests
