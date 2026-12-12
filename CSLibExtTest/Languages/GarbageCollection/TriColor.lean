/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.GarbageCollection.TriColor

/-!
# Tests for tri-color marking invariants

A three-cell chain checks propagation paths, the implication from P1 to P2, monotonic darkening,
and the distinguished-edge behavior of P3.
-/

@[expose] public section

namespace Cslib.GarbageCollection.TriColorTests

open Cslib.IMP Relation

private def cells : Finset Nat := {0, 1, 2}

private abbrev edge (a b : Nat) : Prop :=
  (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2)

private def heap : HeapGraph Nat :=
  ⟨cells, ⟨fun a b => edge a.val b.val⟩, {a | a.val = 0}⟩

private abbrev Cell := {a // a ∈ heap.cells}

private theorem heap_cells : heap.cells = cells := rfl

private theorem heap_adj_iff (a b : Cell) : heap.graph.Adj a b ↔ edge a.val b.val := Iff.rfl

private theorem heap_root_iff (a : Cell) : a ∈ heap.roots ↔ a.val = 0 := Iff.rfl

private def c0 : Cell := ⟨0, heap_cells.symm ▸ (by decide : 0 ∈ cells)⟩
private def c1 : Cell := ⟨1, heap_cells.symm ▸ (by decide : 1 ∈ cells)⟩
private def c2 : Cell := ⟨2, heap_cells.symm ▸ (by decide : 2 ∈ cells)⟩

private def propagationColor (v : Cell) : MarkColor :=
  if v.val = 0 then .gray else .white

private theorem edge01 : heap.graph.Adj c0 c1 :=
  (heap_adj_iff c0 c1).mpr (Or.inl ⟨rfl, rfl⟩)

private theorem edge12 : heap.graph.Adj c1 c2 :=
  (heap_adj_iff c1 c2).mpr (Or.inr ⟨rfl, rfl⟩)

/-- The chain from gray `0` through white `1` to white `2` is a propagation path. -/
example : PropagationPath heap propagationColor c2 := by
  refine ⟨c0, by simp [propagationColor, c0], ?_⟩
  exact (TransGen.single ⟨edge01, by simp [propagationColor, c1]⟩).tail
    ⟨edge12, by simp [propagationColor, c2]⟩

private theorem strong : StrongTricolorInvariant heap propagationColor := by
  intro u v huv hu
  by_cases h0 : u.val = 0 <;> simp [propagationColor, h0] at hu

private theorem roots_not_white : ∀ r ∈ heap.roots, propagationColor r ≠ .white := by
  intro r hr
  have hr0 : r.val = 0 := (heap_root_iff r).mp hr
  simp [propagationColor, hr0]

/-- On the chain, P2 follows from P1 and the nonwhite root. -/
example : PropagationInvariant heap propagationColor :=
  strong.propagationInvariant roots_not_white

/-- Changing only the root from white to gray makes no cell lighter. -/
example : MarkingMonotone (fun _ : Cell => .white) propagationColor := by
  intro v
  simp [MarkColor.NoLighter, MarkColor.rank, propagationColor]

private def lastEdgeColor (v : Cell) : MarkColor :=
  if v.val = 0 then .black else .white

/-- The only black-to-white edge is the distinguished last edge `0 → 1`. -/
example : LastEdgeInvariant heap lastEdgeColor (some (c0, c1)) := by
  intro u v huv hu hv
  have hu0 : u.val = 0 := by
    simpa [lastEdgeColor] using hu
  have hv1 : v.val = 1 := by
    rcases (heap_adj_iff u v).mp huv with h | h
    · exact h.2
    · exact (Nat.zero_ne_one (hu0.symm.trans h.1)).elim
  have huc0 : u = c0 := Subtype.ext hu0
  have hvc1 : v = c1 := Subtype.ext hv1
  subst u
  subst v
  rfl

/-- With no distinguished last edge, the black-to-white edge `0 → 1` violates P3. -/
example : ¬LastEdgeInvariant heap lastEdgeColor none := by
  intro h
  simpa using (h edge01 (by simp [lastEdgeColor, c0])
    (by simp [lastEdgeColor, c1]))

end Cslib.GarbageCollection.TriColorTests
