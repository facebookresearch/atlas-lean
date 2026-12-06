/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.AlgebraicTopology.SimplicialSet.M08StockHornDeltaOne

/-! # The two included faces of triangles attached along a common inner horn

Both faces use the same degree-two and degree-one pushouts as the middle face. The
cell-side maps preserve the Boolean label, but the pushout identifies the two labelled
copies of each included face with its image on the old horn leg.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial

namespace M08StockHornIncludedFaces

open M08StockHornDegreeOne M08StockHornDeltaOne

abbrev Included := {i : Fin 3 // i ≠ 1}
abbrev faceOperator (i : Included) : op ⦋2⦌ ⟶ op ⦋1⦌ := (SimplexCategory.δ i.val).op

abbrev cellLegOne : (Bool × TriangleEdge) ⟶ Joined :=
  Types.Pushout.inl domainToCell domainToOld

abbrev oldLegOne : HornEdge ⟶ Joined := Types.Pushout.inr domainToCell domainToOld

def labelledHornFace (i : Included) : (Bool × HornTwo) ⟶ (Bool × HornEdge) :=
  ↾fun pair => (pair.1, Horn.map (faceOperator i) pair.2)

def labelledCellFace (i : Included) : (Bool × TriangleTwo) ⟶ (Bool × TriangleEdge) :=
  ↾fun pair => (pair.1, Triangle.map (faceOperator i) pair.2)

abbrev oldHornFace (i : Included) : HornTwo ⟶ HornEdge := Horn.map (faceOperator i)

theorem labelled_cell_square (i : Included) :
    domainToCellTwo ≫ labelledCellFace i = labelledHornFace i ≫ domainToCell := by
  apply ConcreteCategory.ext_apply
  rintro ⟨label, z⟩
  change (label, Triangle.map (faceOperator i) (hornSub.ι.app (op ⦋2⦌) z)) =
    (label, hornSub.ι.app (op ⦋1⦌) (oldHornFace i z))
  have natural_at_z : hornSub.ι.app (op ⦋1⦌) (oldHornFace i z) =
      Triangle.map (faceOperator i) (hornSub.ι.app (op ⦋2⦌) z) :=
    congrArg (fun f : HornTwo ⟶ TriangleEdge => f z) (hornSub.ι.naturality (faceOperator i))
  exact Prod.ext rfl natural_at_z.symm

theorem labelled_old_square (i : Included) :
    domainToOldTwo ≫ oldHornFace i = labelledHornFace i ≫ domainToOld := by
  apply ConcreteCategory.ext_apply
  rintro ⟨label, z⟩
  rfl

theorem compatible (i : Included) :
    domainToCellTwo ≫ (labelledCellFace i ≫ cellLegOne) =
      domainToOldTwo ≫ (oldHornFace i ≫ oldLegOne) := by
  calc
    _ = (labelledHornFace i ≫ domainToCell) ≫ cellLegOne := by
      rw [← Category.assoc, labelled_cell_square i]
    _ = (labelledHornFace i ≫ domainToOld) ≫ oldLegOne := calc
      _ = labelledHornFace i ≫ (domainToCell ≫ cellLegOne) := Category.assoc _ _ _
      _ = labelledHornFace i ≫ (domainToOld ≫ oldLegOne) :=
        congrArg (fun leg : (Bool × HornEdge) ⟶ Joined => labelledHornFace i ≫ leg)
          (Types.Pushout.condition domainToCell domainToOld)
      _ = _ := (Category.assoc _ _ _).symm
    _ = _ := by rw [← labelled_old_square i, Category.assoc]

/-- An included-face map, descended through the original degree-two pushout. -/
noncomputable def deltaIncluded (i : Included) : JoinedTwo ⟶ Joined :=
  degreeTwo_pushout.desc (labelledCellFace i ≫ cellLegOne) (oldHornFace i ≫ oldLegOne)
    (compatible i)

theorem deltaIncluded_cell_leg (i : Included) :
    cellLegTwo ≫ deltaIncluded i = labelledCellFace i ≫ cellLegOne :=
  degreeTwo_pushout.inl_desc _ _ (compatible i)

theorem deltaIncluded_old_leg (i : Included) :
    oldLegTwo ≫ deltaIncluded i = oldHornFace i ≫ oldLegOne :=
  degreeTwo_pushout.inr_desc _ _ (compatible i)

private theorem face_of_top (i : Included) :
    Triangle.map (faceOperator i) topSimplex = standardFace i.val := by
  have h := SSet.stdSimplex.map_objEquiv_symm.{0} (𝟙 ⦋2⦌) (faceOperator i)
  change Triangle.map (faceOperator i) topSimplex =
    SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ i.val ≫ 𝟙 ⦋2⦌) at h
  rw [Category.comp_id] at h
  exact h

theorem deltaIncluded_whole (i : Included) (label : Bool) :
    deltaIncluded i (wholeTriangle label) = oldEdge (includedFace i.val i.property) := by
  calc
    _ = cellEdge label (Triangle.map (faceOperator i) topSimplex) :=
      congrArg (fun f : (Bool × TriangleTwo) ⟶ Joined => f (label, topSimplex))
        (deltaIncluded_cell_leg i)
    _ = cellEdge label (standardFace i.val) := congrArg (cellEdge label) (face_of_top i)
    _ = _ := horn_glued_on_each_label label (includedFace i.val i.property)

noncomputable abbrev deltaZero : JoinedTwo ⟶ Joined := deltaIncluded ⟨0, by decide⟩
noncomputable abbrev deltaTwo : JoinedTwo ⟶ Joined := deltaIncluded ⟨2, by decide⟩

theorem deltaZero_whole (label : Bool) :
    deltaZero (wholeTriangle label) = oldEdge (includedFace 0 (by decide)) :=
  deltaIncluded_whole ⟨0, by decide⟩ label

theorem deltaTwo_whole (label : Bool) :
    deltaTwo (wholeTriangle label) = oldEdge (includedFace 2 (by decide)) :=
  deltaIncluded_whole ⟨2, by decide⟩ label

theorem deltaIncluded_same_old_face (i : Included) :
    deltaIncluded i (wholeTriangle false) = deltaIncluded i (wholeTriangle true) :=
  (deltaIncluded_whole i false).trans (deltaIncluded_whole i true).symm

theorem deltaIncluded_whole_ne_missing (i : Included) (label missingLabel : Bool) :
    deltaIncluded i (wholeTriangle label) ≠ missingEdge missingLabel := by
  rw [deltaIncluded_whole]
  exact (missing_edge_not_old missingLabel (includedFace i.val i.property)).symm

theorem deltaIncluded_old_ne_missing (i : Included) (z : HornTwo) (label : Bool) :
    deltaIncluded i (oldLegTwo z) ≠ missingEdge label := by
  have hz : deltaIncluded i (oldLegTwo z) = oldEdge (oldHornFace i z) :=
    congrArg (fun f : HornTwo ⟶ Joined => f z) (deltaIncluded_old_leg i)
  rw [hz]
  exact (missing_edge_not_old label (oldHornFace i z)).symm

/-- The old edges `12` and `01` remain distinct in the degree-one pushout. -/
theorem included_old_edges_distinct :
    oldEdge (includedFace 0 (by decide)) ≠ oldEdge (includedFace 2 (by decide)) := by
  intro h
  have monoCell : Mono domainToCell := (CategoryTheory.mono_iff_injective domainToCell).2 (by
    intro left right heq
    change (left.1, left.2.val) = (right.1, right.2.val) at heq
    exact Prod.ext (congrArg (fun pair : Bool × TriangleEdge => pair.1) heq)
      (Subtype.ext (congrArg (fun pair : Bool × TriangleEdge => pair.2) heq)))
  have oldInjective : Function.Injective oldLegOne :=
    (CategoryTheory.mono_iff_injective oldLegOne).1
      (@Types.Pushout.mono_inr _ _ _ domainToCell domainToOld monoCell)
  have hFaces : standardFace 0 = standardFace 2 :=
    congrArg (fun edge : HornEdge => edge.val) (oldInjective h)
  have hFirst := congrArg (fun edge : TriangleEdge => edge (0 : Fin 2)) hFaces
  have first12 : (standardFace 0) (0 : Fin 2) = (1 : Fin 3) := by decide
  have first01 : (standardFace 2) (0 : Fin 2) = (0 : Fin 3) := by decide
  exact (by decide : (1 : Fin 3) ≠ 0) (first12.symm.trans (hFirst.trans first01))

/-- The two face maps land on different old edges, for every pair of cell labels. -/
theorem deltaZero_whole_ne_deltaTwo_whole (leftLabel rightLabel : Bool) :
    deltaZero (wholeTriangle leftLabel) ≠ deltaTwo (wholeTriangle rightLabel) := by
  rw [deltaZero_whole, deltaTwo_whole]
  exact included_old_edges_distinct

end M08StockHornIncludedFaces
