/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.AlgebraicTopology.SimplicialSet.M08StockHornBoolSwap

/-! # Fixed two-simplices of the Boolean involution on the horn pushout

The fixed locus is the image of the original horn's degree-two injection, with a
unique old representative for each fixed point. Neither labelled whole triangle
belongs to that locus.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial

namespace M08StockHornBoolFixedTriangles

open M08StockHornDegreeOne M08StockHornDeltaOne M08StockHornBoolSwap

private theorem labelledHornTwoMono : Mono domainToCellTwo := by
  apply (CategoryTheory.mono_iff_injective domainToCellTwo).2
  intro left right equalImage
  change (left.1, left.2.val) = (right.1, right.2.val) at equalImage
  exact Prod.ext (congrArg (fun pair : Bool × TriangleTwo => pair.1) equalImage)
    (Subtype.ext (congrArg (fun pair : Bool × TriangleTwo => pair.2) equalImage))

private theorem oldLegTwo_injective : Function.Injective oldLegTwo :=
  (CategoryTheory.mono_iff_injective oldLegTwo).1
    (@Types.Pushout.mono_inr _ _ _ domainToCellTwo domainToOldTwo labelledHornTwoMono)

private theorem old_fixed (simplex : HornTwo) :
    swapTwo (oldLegTwo simplex) = oldLegTwo simplex :=
  congrArg (fun f : HornTwo ⟶ JoinedTwo => f simplex) swapTwo_old_leg

private theorem glue_two (label : Bool) (simplex : HornTwo) :
    cellLegTwo (label, hornSub.ι.app (op ⦋2⦌) simplex) = oldLegTwo simplex :=
  congrArg (fun f : (Bool × HornTwo) ⟶ JoinedTwo => f (label, simplex)) degreeTwo_pushout.w

/-- A cell representative is fixed precisely when its simplex is in the original horn. -/
theorem swapTwo_cell_fixed_iff_horn (label : Bool) (simplex : TriangleTwo) :
    swapTwo (cellLegTwo (label, simplex)) = cellLegTwo (label, simplex) ↔
      simplex ∈ hornSub.obj (op ⦋2⦌) := by
  constructor
  · intro fixedCell
    have swapCell : swapTwo (cellLegTwo (label, simplex)) =
        cellLegTwo (Bool.not label, simplex) :=
      congrArg (fun f : (Bool × TriangleTwo) ⟶ JoinedTwo => f (label, simplex)) swapTwo_cell_leg
    have equalCells := fixedCell.symm.trans swapCell
    change (Quot.mk (Types.Pushout.Rel domainToCellTwo domainToOldTwo)
      (Sum.inl (label, simplex)) : JoinedTwo) =
      Quot.mk _ (Sum.inl (Bool.not label, simplex)) at equalCells
    have related := (@Types.Pushout.quot_mk_eq_iff _ _ _ domainToCellTwo domainToOldTwo
      labelledHornTwoMono (Sum.inl (label, simplex))
      (Sum.inl (Bool.not label, simplex))).1 equalCells
    rcases (Types.Pushout.inl_rel'_inl_iff domainToCellTwo domainToOldTwo
      (label, simplex) (Bool.not label, simplex)).1 related with same | ⟨source, _, _, hsource, _⟩
    · have different : label ≠ Bool.not label := by cases label <;> decide
      exact (different (congrArg (fun pair : Bool × TriangleTwo => pair.1) same)).elim
    · change (label, simplex) = (source.1, source.2.val) at hsource
      have coordinate : simplex = source.2.val :=
        congrArg (fun pair : Bool × TriangleTwo => pair.2) hsource
      rw [coordinate]
      exact source.2.property
  · intro inHorn
    let old : HornTwo := ⟨simplex, inHorn⟩
    have glued : cellLegTwo (label, simplex) = oldLegTwo old := glue_two label old
    rw [glued]
    exact old_fixed old

/-- Every fixed point is represented on the exact old horn injection. -/
theorem swapTwo_fixed_iff_old (point : JoinedTwo) :
    swapTwo point = point ↔ point ∈ Set.range oldLegTwo := by
  constructor
  · intro fixedPoint
    rcases Types.eq_or_eq_of_isPushout degreeTwo_pushout point with
      ⟨⟨label, simplex⟩, readback⟩ | ⟨old, readback⟩
    · rw [← readback] at fixedPoint
      have inHorn := (swapTwo_cell_fixed_iff_horn label simplex).1 fixedPoint
      let old : HornTwo := ⟨simplex, inHorn⟩
      have glued : cellLegTwo (label, simplex) = oldLegTwo old := glue_two label old
      exact ⟨old, glued.symm.trans readback⟩
    · exact ⟨old, readback⟩
  · rintro ⟨old, rfl⟩
    exact old_fixed old

/-- The original old horn representative of each fixed point is unique. -/
theorem swapTwo_fixed_iff_unique_old (point : JoinedTwo) :
    swapTwo point = point ↔ ∃! simplex : HornTwo, oldLegTwo simplex = point := by
  constructor
  · intro fixedPoint
    obtain ⟨old, readback⟩ := (swapTwo_fixed_iff_old point).1 fixedPoint
    refine ⟨old, readback, ?_⟩
    intro other otherReadback
    exact oldLegTwo_injective (otherReadback.trans readback.symm)
  · rintro ⟨old, readback, _⟩
    exact (swapTwo_fixed_iff_old point).2 ⟨old, readback⟩

private theorem whole_not_fixed (label : Bool) :
    swapTwo (wholeTriangle label) ≠ wholeTriangle label := by
  intro fixedTriangle
  have inHorn := (swapTwo_cell_fixed_iff_horn label topSimplex).1 fixedTriangle
  exact SSet.objEquiv_symm_notMem_horn_of_isIso.{0} (1 : Fin 3) (𝟙 ⦋2⦌) inHorn

/-- Neither of the two original labelled whole triangles is fixed. -/
theorem swapTwo_both_whole_not_fixed :
    (swapTwo (wholeTriangle false) ≠ wholeTriangle false) ∧
      (swapTwo (wholeTriangle true) ≠ wholeTriangle true) :=
  ⟨whole_not_fixed false, whole_not_fixed true⟩

end M08StockHornBoolFixedTriangles
