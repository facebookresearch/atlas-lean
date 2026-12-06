/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.AlgebraicTopology.SimplicialSet.M08StockHornIncludedFaces

/-! # The common vertex of the two included horn edges

On the edge `12` take its initial vertex, and on `01` take its final vertex.
The two routes from a labelled triangle meet at vertex `1` in the original horn.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial

namespace M08StockHornSharedVertex

open M08StockHornDegreeOne M08StockHornDeltaOne M08StockHornIncludedFaces

abbrev TriangleVertex : Type := Triangle.obj (op ⦋0⦌)
abbrev HornVertex : Type := Horn.obj (op ⦋0⦌)
abbrev edge12 : HornEdge := includedFace 0 (by decide)
abbrev edge01 : HornEdge := includedFace 2 (by decide)

/-- The original vertex `1` of the old inner horn. -/
def sharedVertex : HornVertex := SSet.horn.const 0 (1 : Fin 3) (1 : Fin 3) (op ⦋0⦌)

abbrev vertexOperator (j : Fin 2) : op ⦋1⦌ ⟶ op ⦋0⦌ := (SimplexCategory.δ j).op
abbrev hornVertexMap (j : Fin 2) : HornEdge ⟶ HornVertex := Horn.map (vertexOperator j)

/-- Every vertex of the ambient triangle already lies in the original horn. -/
def asOldVertex (vertex : TriangleVertex) : HornVertex :=
  ⟨vertex, by
    change vertex ∈ hornSub.obj (op ⦋0⦌)
    rw [SSet.horn_obj_zero 0 (1 : Fin 3)]
    exact Set.mem_univ _⟩

def cellVertexMap (j : Fin 2) : (Bool × TriangleEdge) ⟶ HornVertex :=
  ↾fun pair => asOldVertex (Triangle.map (vertexOperator j) pair.2)

theorem vertex_compatible (j : Fin 2) :
    domainToCell ≫ cellVertexMap j = domainToOld ≫ hornVertexMap j := by
  apply ConcreteCategory.ext_apply
  rintro ⟨_, edge⟩
  change asOldVertex (Triangle.map (vertexOperator j) (hornSub.ι.app (op ⦋1⦌) edge)) =
    hornVertexMap j edge
  apply Subtype.ext
  change Triangle.map (vertexOperator j) (hornSub.ι.app (op ⦋1⦌) edge) =
    hornSub.ι.app (op ⦋0⦌) (hornVertexMap j edge)
  exact (congrArg (fun f : HornEdge ⟶ TriangleVertex => f edge)
    (hornSub.ι.naturality (vertexOperator j))).symm

theorem degreeOne_pushout : IsPushout domainToCell domainToOld cellLegOne oldLegOne :=
  IsPushout.of_isColimit (Types.Pushout.isColimitCocone domainToCell domainToOld)

/-- Take an endpoint in the degree-one pushout and read it in the old horn. -/
noncomputable def vertexStep (j : Fin 2) : Joined ⟶ HornVertex :=
  degreeOne_pushout.desc (cellVertexMap j) (hornVertexMap j) (vertex_compatible j)

theorem vertexStep_cell_leg (j : Fin 2) : cellLegOne ≫ vertexStep j = cellVertexMap j :=
  degreeOne_pushout.inl_desc _ _ (vertex_compatible j)

theorem vertexStep_old_leg (j : Fin 2) : oldLegOne ≫ vertexStep j = hornVertexMap j :=
  degreeOne_pushout.inr_desc _ _ (vertex_compatible j)

theorem vertexStep_cell (j : Fin 2) (label : Bool) (edge : TriangleEdge) :
    vertexStep j (cellEdge label edge) = asOldVertex (Triangle.map (vertexOperator j) edge) :=
  congrArg (fun f : (Bool × TriangleEdge) ⟶ HornVertex => f (label, edge)) (vertexStep_cell_leg j)

theorem vertexStep_old (j : Fin 2) (edge : HornEdge) :
    vertexStep j (oldEdge edge) = hornVertexMap j edge :=
  congrArg (fun f : HornEdge ⟶ HornVertex => f edge) (vertexStep_old_leg j)

private theorem included_vertex_eq_shared (i : Included) (j : Fin 2)
    (h : (SimplexCategory.δ j ≫ SimplexCategory.δ i.val) (0 : Fin 1) = (1 : Fin 3)) :
    hornVertexMap j (includedFace i.val i.property) = sharedVertex := by
  let edge := includedFace i.val i.property
  apply Subtype.ext
  change (hornVertexMap j edge).val = sharedVertex.val
  have natural_at_edge : (hornVertexMap j edge).val =
      Triangle.map (vertexOperator j) (standardFace i.val) :=
    congrArg (fun f : HornEdge ⟶ TriangleVertex => f edge) (hornSub.ι.naturality (vertexOperator j))
  rw [natural_at_edge]
  have face_read := SSet.stdSimplex.map_objEquiv_symm.{0}
    (SimplexCategory.δ i.val) (vertexOperator j)
  change Triangle.map (vertexOperator j) (standardFace i.val) =
    SSet.stdSimplex.objEquiv.{0}.symm (SimplexCategory.δ j ≫ SimplexCategory.δ i.val) at face_read
  rw [face_read]
  apply SSet.stdSimplex.ext.{0} (n := 2) (d := 0)
  intro point
  have point_zero : point = (0 : Fin 1) := by
    apply Fin.ext
    change point.val = 0
    exact Nat.le_antisymm (Nat.le_of_lt_succ point.isLt) (Nat.zero_le _)
  subst point
  calc
    _ = (SimplexCategory.δ j ≫ SimplexCategory.δ i.val) (0 : Fin 1) :=
      SSet.stdSimplex.objEquiv_symm_apply.{0} _ _
    _ = (1 : Fin 3) := h
    _ = _ := (SSet.horn.const_val_apply.{0} 0 (1 : Fin 3) (1 : Fin 3) (0 : Fin 1)).symm

theorem edge12_at_shared : hornVertexMap 1 edge12 = sharedVertex :=
  included_vertex_eq_shared ⟨0, by decide⟩ 1 (by decide)

theorem edge01_at_shared : hornVertexMap 0 edge01 = sharedVertex :=
  included_vertex_eq_shared ⟨2, by decide⟩ 0 (by decide)

/-- Through edge `12`, then its initial vertex. -/
noncomputable abbrev walkVia12 : JoinedTwo ⟶ HornVertex := deltaZero ≫ vertexStep 1

/-- Through edge `01`, then its final vertex. -/
noncomputable abbrev walkVia01 : JoinedTwo ⟶ HornVertex := deltaTwo ≫ vertexStep 0

theorem walkVia12_whole (label : Bool) : walkVia12 (wholeTriangle label) = sharedVertex := by
  change vertexStep 1 (deltaZero (wholeTriangle label)) = sharedVertex
  calc
    _ = vertexStep 1 (oldEdge edge12) :=
      congrArg (fun edge : Joined => vertexStep 1 edge) (deltaZero_whole label)
    _ = hornVertexMap 1 edge12 := vertexStep_old 1 edge12
    _ = _ := edge12_at_shared

theorem walkVia01_whole (label : Bool) : walkVia01 (wholeTriangle label) = sharedVertex := by
  change vertexStep 0 (deltaTwo (wholeTriangle label)) = sharedVertex
  calc
    _ = vertexStep 0 (oldEdge edge01) :=
      congrArg (fun edge : Joined => vertexStep 0 edge) (deltaTwo_whole label)
    _ = hornVertexMap 0 edge01 := vertexStep_old 0 edge01
    _ = _ := edge01_at_shared

/-- The walks pass through distinct old edges and meet for either choice of labels. -/
theorem distinct_edges_share_vertex (label12 label01 : Bool) :
    deltaZero (wholeTriangle label12) ≠ deltaTwo (wholeTriangle label01) ∧
      walkVia12 (wholeTriangle label12) = walkVia01 (wholeTriangle label01) :=
  ⟨deltaZero_whole_ne_deltaTwo_whole label12 label01,
    (walkVia12_whole label12).trans (walkVia01_whole label01).symm⟩

end M08StockHornSharedVertex
