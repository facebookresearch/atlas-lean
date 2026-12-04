/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SimplicialSet.StandardSimplexBoundaryColimit
public import MathlibExt.CategoryTheory.Reedy.Boundary
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Limits.Opposites

/-!
# Matching cones of simplex cotensors

The actual standard-boundary face colimit becomes the simplex matching
limit under the opposite-boundary equivalence. A right adjoint preserves
that complete cone. Every projection and the matching map retain their
original boundary and simplex maps.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
universe w u v
open CategoryTheory Limits Opposite Simplicial

namespace CategoryTheory.SimplicialCotensorMatching

open ReedyStructure.BoundaryOpposite

/-- The simplex matching index is the opposite of its proper-face index. -/
@[implicit_reducible]
def indexEquivalence (j : SimplexCategory) :
    SimplexCategory.reedyOp.Matching (op j) ≌
      (SimplexCategory.reedy.Latching j)ᵒᵖ :=
  equivalence SimplexCategory.reedy j

/-- The entire parameter diagram retains the original standard-simplex maps. -/
def parameterDiagramIso (j : SimplexCategory) :
    SimplexCategory.reedyOp.matchingDiagram SSet.stdSimplex.{w}.op (op j) ≅
      (indexEquivalence j).functor ⋙
        (SimplexCategory.reedy.latchingDiagram SSet.stdSimplex j).op :=
  diagramIso SimplexCategory.reedy SSet.stdSimplex j

/-- The standard boundary supplies the full original matching parameter cone. -/
@[implicit_reducible]
def parameterCone (j : SimplexCategory) :
    Cone (SimplexCategory.reedyOp.matchingDiagram SSet.stdSimplex.{w}.op (op j)) :=
  (Cone.postcompose (parameterDiagramIso j).inv).obj
    ((SSet.StandardSimplexBoundaryColimit.boundaryCocone j).op.whisker
      (indexEquivalence j).functor)

/-- The genuine face colimit proves the entire parameter matching limit. -/
def parameterIsLimit (j : SimplexCategory) : IsLimit (parameterCone.{w} j) :=
  (IsLimit.postcomposeInvEquiv (parameterDiagramIso j)
    ((SSet.StandardSimplexBoundaryColimit.boundaryCocone j).op.whisker
      (indexEquivalence j).functor)).symm
    ((SSet.StandardSimplexBoundaryColimit.isColimit j).op.whiskerEquivalence
      (indexEquivalence j))

/-- Each original proper face retains its complete standard-boundary map. -/
@[implicit_reducible]
def faceMap (j : SimplexCategory) (b : SimplexCategory.reedyOp.Matching (op j)) :
    SSet.stdSimplex.{w}.obj (SimplexCategory.reedyOp.matchingTarget b).unop ⟶
      (SSet.boundary j.len : SSet.{w}) :=
  (SSet.StandardSimplexBoundaryColimit.boundaryCocone j).ι.app
    ((indexEquivalence j).functor.obj b).unop

/-- The full face leg followed by the boundary inclusion is the original simplex operator. -/
theorem faceMap_ι (j : SimplexCategory)
    (b : SimplexCategory.reedyOp.Matching (op j)) :
    faceMap.{w} j b ≫ (SSet.boundary j.len).ι =
      SSet.stdSimplex.map (SimplexCategory.reedyOp.matchingArrow b).unop :=
  SSet.StandardSimplexBoundaryColimit.boundaryCocone_ι
    ((indexEquivalence j).functor.obj b).unop

variable {C : Type u} [Category.{v} C] (F : SSet.{w}ᵒᵖ ⥤ C)

/-- The original simplex cotensor diagram retains every parameter map. -/
@[implicit_reducible]
def resolution : SimplicialObject C := SSet.stdSimplex.op ⋙ F

/-- Applying the actual cotensor gives its full matching cone. -/
@[implicit_reducible]
def matchingCone (j : SimplexCategory) :
    Cone (SimplexCategory.reedyOp.matchingDiagram (resolution F) (op j)) :=
  F.mapCone (parameterCone j)

/-- Its point is the actual cotensor of the standard boundary. -/
theorem matchingCone_point (j : SimplexCategory) :
    (matchingCone F j).pt = F.obj (op (SSet.boundary j.len : SSet.{w})) := rfl

/-- Each projection is the image of its original entire proper-face map. -/
theorem matchingCone_π (j : SimplexCategory)
    (b : SimplexCategory.reedyOp.Matching (op j)) :
    (matchingCone F j).π.app b = F.map (faceMap.{w} j b).op := by
  exact congrArg F.map
    (Category.comp_id (((SSet.StandardSimplexBoundaryColimit.boundaryCocone j).ι.app
      ((indexEquivalence j).functor.obj b).unop).op))

/-- The original boundary map has exactly the same face projections as the matching map. -/
theorem boundaryMap_projection (j : SimplexCategory)
    (b : SimplexCategory.reedyOp.Matching (op j)) :
    F.map (SSet.boundary j.len).ι.op ≫ (matchingCone F j).π.app b =
      (resolution F).map (SimplexCategory.reedyOp.matchingArrow b) := by
  rw [matchingCone_π, ← F.map_comp, ← op_comp, faceMap_ι]
  rfl

variable (G : C ⥤ SSet.{w}ᵒᵖ) (adj : G ⊣ F)

/-- The actual adjunction preserves the complete constructed matching limit. -/
def matchingIsLimit (j : SimplexCategory) : IsLimit (matchingCone F j) := by
  letI : PreservesLimitsOfSize.{0, 0} F := adj.rightAdjoint_preservesLimits
  exact isLimitOfPreserves F (parameterIsLimit j)

/-- The full caller matching map is the cotensor of the original boundary inclusion. -/
theorem matchingMapWith_eq_boundaryMap (j : SimplexCategory) :
    SimplexCategory.reedyOp.matchingMapWith (resolution F) (op j)
      (matchingCone F j) (matchingIsLimit F G adj j) =
        F.map (SSet.boundary j.len).ι.op := by
  apply (matchingIsLimit F G adj j).hom_ext
  intro b
  rw [SimplexCategory.reedyOp.matchingMapWith_π]
  exact (boundaryMap_projection F j b).symm

end CategoryTheory.SimplicialCotensorMatching
