/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SimplicialObject.CotensorMatching
public import MathlibExt.CategoryTheory.Reedy.Corner

/-!
# Complete matching comparisons for simplex cotensors

Natural transformations retain their entire boundary component in the
constructed matching cones. The canonical matching arrow is identified
with the original cotensor boundary arrow, including both comparison maps.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
universe w u v
open CategoryTheory Limits Opposite Simplicial

namespace CategoryTheory.SimplicialCotensorMatching

variable {C : Type u} [Category.{v} C]

/-- A full coefficient transformation acts at every original simplex cotensor. -/
def resolutionMap {F F' : SSet.{w}ᵒᵖ ⥤ C} (α : F ⟶ F') :
    resolution F ⟶ resolution F' :=
  Functor.whiskerLeft SSet.stdSimplex.op α

/-- Every actual degree retains the original coefficient transformation component. -/
theorem resolutionMap_app {F F' : SSet.{w}ᵒᵖ ⥤ C} (α : F ⟶ F')
    (j : SimplexCategoryᵒᵖ) :
    (resolutionMap α).app j = α.app (SSet.stdSimplex.op.obj j) := rfl

variable {F F' : SSet.{w}ᵒᵖ ⥤ C} (α : F ⟶ F')
  (G' : C ⥤ SSet.{w}ᵒᵖ) (adj' : G' ⊣ F')

/-- The complete caller matching comparison is the original boundary component. -/
theorem matchingComparisonWith_eq_boundary (j : SimplexCategory) :
    SimplexCategory.reedyOp.matchingComparisonWith (resolutionMap α) (op j)
      (matchingCone F j) (matchingCone F' j) (matchingIsLimit F' G' adj' j) =
        α.app (op (SSet.boundary j.len : SSet.{w})) := by
  apply (matchingIsLimit F' G' adj' j).hom_ext
  intro b
  rw [SimplexCategory.reedyOp.matchingComparisonWith_π, matchingCone_π, matchingCone_π]
  exact α.naturality (faceMap.{w} j b).op

section Canonical

variable [∀ j, HasLimitsOfShape (SimplexCategory.reedyOp.Matching j) C]
  (F : SSet.{w}ᵒᵖ ⥤ C) (G : C ⥤ SSet.{w}ᵒᵖ) (adj : G ⊣ F)

/-- The actual canonical matching object is the cotensor of the complete standard boundary. -/
def boundaryIso (j : SimplexCategory) :
    limit (SimplexCategory.reedyOp.matchingDiagram (resolution F) (op j)) ≅
      F.obj (op (SSet.boundary j.len : SSet.{w})) :=
  (ReedyStructure.matchingLimitIso SimplexCategory.reedyOp (op j) (resolution F)
    (matchingCone F j) (matchingIsLimit F G adj j)).symm

/-- Every canonical projection retains its original proper-face map. -/
@[reassoc]
theorem boundaryIso_inv_π (j : SimplexCategory)
    (b : SimplexCategory.reedyOp.Matching (op j)) :
    (boundaryIso F G adj j).inv ≫
      limit.π (SimplexCategory.reedyOp.matchingDiagram (resolution F) (op j)) b =
        F.map (faceMap.{w} j b).op := by
  rw [boundaryIso, Iso.symm_inv, ReedyStructure.matchingLimitIso_π, matchingCone_π]

/-- The inverse comparison retains the same entire canonical matching projection. -/
@[reassoc]
theorem boundaryIso_hom_faceMap (j : SimplexCategory)
    (b : SimplexCategory.reedyOp.Matching (op j)) :
    (boundaryIso F G adj j).hom ≫ F.map (faceMap.{w} j b).op =
      limit.π (SimplexCategory.reedyOp.matchingDiagram (resolution F) (op j)) b := by
  rw [← matchingCone_π F, boundaryIso, Iso.symm_hom,
    ReedyStructure.matchingLimitIso_inv_π]

/-- The full canonical matching map retains the original entire boundary inclusion. -/
theorem matchingMap_eq_boundary (j : SimplexCategory) :
    ReedyStructure.matchingMap SimplexCategory.reedyOp (resolution F) (op j) ≫
      (boundaryIso F G adj j).hom = F.map (SSet.boundary j.len).ι.op := by
  have h := ReedyStructure.matchingMapWith_limitIso SimplexCategory.reedyOp
    (op j) (resolution F) (matchingCone F j) (matchingIsLimit F G adj j)
  rw [matchingMapWith_eq_boundaryMap F G adj] at h
  rw [← h, Category.assoc]
  rw [boundaryIso, Iso.symm_hom, Iso.hom_inv_id, Category.comp_id]

/-- The complete matching arrow, including its source and target, is the boundary cotensor. -/
def matchingArrowIso (j : SimplexCategory) :
    Arrow.mk (ReedyStructure.matchingMap SimplexCategory.reedyOp (resolution F) (op j)) ≅
      Arrow.mk (F.map (SSet.boundary j.len).ι.op) :=
  Arrow.isoMk (Iso.refl ((resolution F).obj (op j))) (boundaryIso F G adj j) (by
    change (𝟙 _) ≫ F.map (SSet.boundary j.len).ι.op =
      ReedyStructure.matchingMap SimplexCategory.reedyOp (resolution F) (op j) ≫
        (boundaryIso F G adj j).hom
    rw [Category.id_comp]
    exact (matchingMap_eq_boundary F G adj j).symm)

end Canonical
end CategoryTheory.SimplicialCotensorMatching
