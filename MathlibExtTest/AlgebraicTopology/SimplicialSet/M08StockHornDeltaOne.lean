/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.AlgebraicTopology.SimplicialSet.M08StockHornDegreeOne

/-! # The middle face on two triangles attached along a common horn

The single coface `δ₁ : [1] ⟶ [2]` induces a map from the degree-two pushout to the
fixed degree-one pushout. It preserves the label on the cell leg and restricts along
the original horn on the old leg.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial

namespace M08StockHornDeltaOne

open M08StockHornDegreeOne

abbrev Triangle : SSet.{0} := Δ[2]
abbrev Horn : SSet.{0} := hornSub
abbrev TriangleTwo : Type := Triangle.obj (op ⦋2⦌)
abbrev HornTwo : Type := Horn.obj (op ⦋2⦌)

/-- The labelled degree-two component of the literal horn inclusion. -/
def domainToCellTwo : (Bool × HornTwo) ⟶ (Bool × TriangleTwo) :=
  ↾fun pair => (pair.1, hornSub.ι.app (op ⦋2⦌) pair.2)

def domainToOldTwo : (Bool × HornTwo) ⟶ HornTwo := ↾fun pair => pair.2

abbrev JoinedTwo := Types.Pushout domainToCellTwo domainToOldTwo

abbrev cellLegTwo : (Bool × TriangleTwo) ⟶ JoinedTwo :=
  Types.Pushout.inl domainToCellTwo domainToOldTwo

abbrev oldLegTwo : HornTwo ⟶ JoinedTwo :=
  Types.Pushout.inr domainToCellTwo domainToOldTwo

theorem degreeTwo_pushout : IsPushout domainToCellTwo domainToOldTwo cellLegTwo oldLegTwo :=
  IsPushout.of_isColimit (Types.Pushout.isColimitCocone domainToCellTwo domainToOldTwo)

abbrev faceOp : op ⦋2⦌ ⟶ op ⦋1⦌ := (SimplexCategory.δ (1 : Fin 3)).op

def cellToOne : (Bool × TriangleTwo) ⟶ Joined :=
  ↾fun pair => cellEdge pair.1 (Triangle.map faceOp pair.2)

def oldToOne : HornTwo ⟶ Joined :=
  ↾fun z => oldEdge (Horn.map faceOp z)

theorem face_compatible : domainToCellTwo ≫ cellToOne = domainToOldTwo ≫ oldToOne := by
  apply ConcreteCategory.ext_apply
  rintro ⟨label, z⟩
  change cellEdge label (Triangle.map faceOp (hornSub.ι.app (op ⦋2⦌) z)) =
    oldEdge (Horn.map faceOp z)
  have natural_at_z : hornSub.ι.app (op ⦋1⦌) (Horn.map faceOp z) =
      Triangle.map faceOp (hornSub.ι.app (op ⦋2⦌) z) :=
    congrArg (fun f : HornTwo ⟶ TriangleEdge => f z) (hornSub.ι.naturality faceOp)
  rw [← natural_at_z]
  exact horn_glued_on_each_label label (Horn.map faceOp z)

/-- The face map induced by the degree-two pushout, with the original degree-one target. -/
noncomputable def deltaOne : JoinedTwo ⟶ Joined :=
  degreeTwo_pushout.desc cellToOne oldToOne face_compatible

theorem deltaOne_cell_leg : cellLegTwo ≫ deltaOne = cellToOne :=
  degreeTwo_pushout.inl_desc cellToOne oldToOne face_compatible

theorem deltaOne_old_leg : oldLegTwo ≫ deltaOne = oldToOne :=
  degreeTwo_pushout.inr_desc cellToOne oldToOne face_compatible

theorem deltaOne_cell (label : Bool) (z : TriangleTwo) :
    deltaOne (cellLegTwo (label, z)) = cellEdge label (Triangle.map faceOp z) :=
  congrArg (fun f : (Bool × TriangleTwo) ⟶ Joined => f (label, z)) deltaOne_cell_leg

theorem deltaOne_old (z : HornTwo) :
    deltaOne (oldLegTwo z) = oldEdge (Horn.map faceOp z) :=
  congrArg (fun f : HornTwo ⟶ Joined => f z) deltaOne_old_leg

abbrev topSimplex : TriangleTwo := SSet.stdSimplex.objEquiv.symm (𝟙 ⦋2⦌)

def wholeTriangle (label : Bool) : JoinedTwo := cellLegTwo (label, topSimplex)

private theorem face_of_top : Triangle.map faceOp topSimplex = standardFace 1 := by
  have h := SSet.stdSimplex.map_objEquiv_symm.{0} (𝟙 ⦋2⦌) faceOp
  change Triangle.map faceOp topSimplex =
    SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ (1 : Fin 3) ≫ 𝟙 ⦋2⦌) at h
  rw [Category.comp_id] at h
  exact h

theorem deltaOne_whole (label : Bool) : deltaOne (wholeTriangle label) = missingEdge label := by
  calc
    _ = cellEdge label (Triangle.map faceOp topSimplex) := deltaOne_cell label topSimplex
    _ = _ := congrArg (cellEdge label) face_of_top

theorem deltaOne_whole_distinct :
    deltaOne (wholeTriangle false) ≠ deltaOne (wholeTriangle true) := by
  rw [deltaOne_whole false, deltaOne_whole true]
  exact missing_edges_distinct

theorem deltaOne_whole_not_old (label : Bool) (edge : HornEdge) :
    deltaOne (wholeTriangle label) ≠ oldEdge edge := by
  rw [deltaOne_whole]
  exact missing_edge_not_old label edge

end M08StockHornDeltaOne
