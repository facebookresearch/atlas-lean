/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.AlgebraicTopology.SimplicialSet.M08StockHornBoolSwap

/-! # Fixed edges of the Boolean involution on the horn pushout

The old horn injection parametrizes the fixed edges. A cell representative is fixed
exactly when its simplex coordinate belongs to the original horn.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial

namespace M08StockHornBoolFixedEdges

open M08StockHornDegreeOne M08StockHornBoolSwap

private theorem labelledHornMono : Mono domainToCell := by
  apply (CategoryTheory.mono_iff_injective domainToCell).2
  intro left right equalImage
  change (left.1, left.2.val) = (right.1, right.2.val) at equalImage
  exact Prod.ext (congrArg (fun pair : Bool × TriangleEdge => pair.1) equalImage)
    (Subtype.ext (congrArg (fun pair : Bool × TriangleEdge => pair.2) equalImage))

private theorem oldLegOne_injective : Function.Injective oldLegOne :=
  (CategoryTheory.mono_iff_injective oldLegOne).1
    (@Types.Pushout.mono_inr _ _ _ domainToCell domainToOld labelledHornMono)

private theorem swap_cell (label : Bool) (edge : TriangleEdge) :
    swapOne (cellLegOne (label, edge)) = cellLegOne (Bool.not label, edge) :=
  congrArg (fun f : (Bool × TriangleEdge) ⟶ Joined => f (label, edge)) swapOne_cell_leg

private theorem swap_old (edge : HornEdge) : swapOne (oldLegOne edge) = oldLegOne edge :=
  congrArg (fun f : HornEdge ⟶ Joined => f edge) swapOne_old_leg

private theorem swap_moves_outside (label : Bool) (edge : TriangleEdge)
    (outside : (label, edge) ∉ Set.range domainToCell) :
    swapOne (cellLegOne (label, edge)) ≠ cellLegOne (label, edge) := by
  intro isFixed
  have equalCells : cellLegOne (label, edge) = cellLegOne (Bool.not label, edge) :=
    isFixed.symm.trans (swap_cell label edge)
  change (Quot.mk (Types.Pushout.Rel domainToCell domainToOld)
    (Sum.inl (label, edge)) : Joined) = Quot.mk _ (Sum.inl (Bool.not label, edge)) at equalCells
  have related := (@Types.Pushout.quot_mk_eq_iff _ _ _ domainToCell domainToOld
    labelledHornMono (Sum.inl (label, edge)) (Sum.inl (Bool.not label, edge))).1 equalCells
  rcases (Types.Pushout.inl_rel'_inl_iff domainToCell domainToOld
    (label, edge) (Bool.not label, edge)).1 related with same | ⟨source, _, _, readback, _⟩
  · have distinctLabels : label ≠ Bool.not label := by cases label <;> decide
    exact distinctLabels (congrArg (fun pair : Bool × TriangleEdge => pair.1) same)
  · exact outside ⟨source, readback.symm⟩

/-- The fixed elements are exactly the image of the original old horn leg. -/
theorem swapOne_fixed_iff_old (point : Joined) :
    swapOne point = point ↔ point ∈ Set.range oldLegOne := by
  constructor
  · intro isFixed
    rcases Types.eq_or_eq_of_isPushout' pushoutOne.flip point with
      ⟨old, readback⟩ | ⟨⟨label, edge⟩, readback, outside⟩
    · exact ⟨old, readback⟩
    · rw [← readback] at isFixed
      exact (swap_moves_outside label edge outside isFixed).elim
  · rintro ⟨edge, rfl⟩
    exact swap_old edge

/-- The old horn representative of a fixed element is unique. -/
theorem swapOne_fixed_iff_unique_old (point : Joined) :
    swapOne point = point ↔ ∃! edge : HornEdge, oldLegOne edge = point := by
  constructor
  · intro isFixed
    obtain ⟨edge, readback⟩ := (swapOne_fixed_iff_old point).1 isFixed
    refine ⟨edge, readback, ?_⟩
    intro other otherReadback
    exact oldLegOne_injective (otherReadback.trans readback.symm)
  · rintro ⟨edge, readback, _⟩
    exact (swapOne_fixed_iff_old point).2 ⟨edge, readback⟩

/-- In a labelled cell, fixedness detects the original horn and not the label. -/
theorem swapOne_cell_fixed_iff_horn (label : Bool) (edge : TriangleEdge) :
    swapOne (cellEdge label edge) = cellEdge label edge ↔ edge ∈ hornSub.obj (op ⦋1⦌) := by
  constructor
  · intro isFixed
    obtain ⟨old, readback⟩ := (swapOne_fixed_iff_old (cellEdge label edge)).1 isFixed
    have equalLegs : cellLegOne (label, edge) = oldLegOne old := readback.symm
    obtain ⟨source, cellReadback, _⟩ := (@Types.Pushout.inl_eq_inr_iff _ _ _
      domainToCell domainToOld labelledHornMono (label, edge) old).1 equalLegs
    change (source.1, source.2.val) = (label, edge) at cellReadback
    have coord : source.2.val = edge :=
      congrArg (fun pair : Bool × TriangleEdge => pair.2) cellReadback
    rw [← coord]
    exact source.2.property
  · intro belongs
    let old : HornEdge := ⟨edge, belongs⟩
    exact (swapOne_fixed_iff_old (cellEdge label edge)).2
      ⟨old, (horn_glued_on_each_label label old).symm⟩

theorem swapOne_missing_not_fixed (label : Bool) :
    swapOne (missingEdge label) ≠ missingEdge label := by
  intro isFixed
  obtain ⟨edge, readback⟩ := (swapOne_fixed_iff_old (missingEdge label)).1 isFixed
  exact missing_edge_not_old label edge readback.symm

end M08StockHornBoolFixedEdges
