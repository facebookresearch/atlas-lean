/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SimplicialObject.CotensorMatchingNaturality

/-!
# Relative matching maps of simplex cotensor resolutions

For a transformation of scalar cotensor functors, the relative matching map of the induced
simplicial transformation is the map into the pullback of the boundary component and the target
boundary restriction. Both original maps into the pullback are retained. This is the relative
matching calculation used in the Reedy right Quillen criterion for a cotensor resolution.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

universe w u v

open CategoryTheory Limits MorphismProperty Opposite

namespace CategoryTheory.SimplicialCotensorMatching

variable {C : Type u} [Category.{v} C]
  {F F' : SSet.{w}ᵒᵖ ⥤ C} (α : F ⟶ F')
  (G : C ⥤ SSet.{w}ᵒᵖ) (adj : G ⊣ F)
  (G' : C ⥤ SSet.{w}ᵒᵖ) (adj' : G' ⊣ F')
  (j : SimplexCategory)
  [∀ k, HasLimitsOfShape (SimplicialObject.reedyStructure.Matching k) C] [HasPullbacks C]

local notation "B" => op (SSet.boundary j.len : SSet)
local notation "ι∂" => Quiver.Hom.op (SSet.Subcomplex.ι (SSet.boundary j.len))
local notation "R" => SimplicialObject.reedyStructure
local notation "mY" => ReedyStructure.matchingMap R (resolution F') (op j)
local notation "mα" =>
  limMap (SimplicialObject.reedyStructure.matchingTransformation (resolutionMap α) (op j))

omit [HasPullbacks C] in
/-- Under the matching-object comparisons, the canonical limit map is the boundary component. -/
theorem limMap_comp_boundaryIso :
    mα ≫ (boundaryIso F' G' adj' j).hom = (boundaryIso F G adj j).hom ≫ α.app B := by
  apply (matchingIsLimit F' G' adj' j).hom_ext
  intro b
  change (_ ≫ _) ≫ F'.map (faceMap j b).op = (_ ≫ _) ≫ F'.map (faceMap j b).op
  rw [Category.assoc, boundaryIso_hom_faceMap, limMap_π, Category.assoc,
    ← α.naturality (faceMap j b).op, ← Category.assoc, boundaryIso_hom_faceMap]
  rfl

/-- The relative boundary cotensor map uses the source restriction and the degree component. -/
def boundaryCorner : F.obj (SSet.stdSimplex.op.obj (op j)) ⟶
    pullback (α.app B) (F'.map ι∂) :=
  pullback.lift (F.map ι∂) (α.app (SSet.stdSimplex.op.obj (op j))) (α.naturality ι∂)

/-- The target of the relative matching map is the pullback of the original boundary maps. -/
def boundaryCornerTargetIso : pullback mα mY ≅ pullback (α.app B) (F'.map ι∂) :=
  asIso (pullback.map _ _ _ _ (boundaryIso F G adj j).hom (𝟙 _)
    (boundaryIso F' G' adj' j).hom (limMap_comp_boundaryIso α G adj G' adj' j)
    (by rw [Category.id_comp]; exact matchingMap_eq_boundary F' G' adj' j))

/-- The target comparison on the first projection is the source matching-object comparison. -/
@[reassoc]
theorem boundaryCornerTargetIso_fst :
    (boundaryCornerTargetIso α G adj G' adj' j).hom ≫ pullback.fst (α.app B) (F'.map ι∂) =
      pullback.fst mα mY ≫ (boundaryIso F G adj j).hom := by
  simp only [boundaryCornerTargetIso, asIso_hom, pullback.map, pullback.lift_fst]

/-- The target comparison on the second projection is the identity on the target degree. -/
@[reassoc]
theorem boundaryCornerTargetIso_snd :
    (boundaryCornerTargetIso α G adj G' adj' j).hom ≫ pullback.snd (α.app B) (F'.map ι∂) =
      pullback.snd mα mY := by
  simp only [boundaryCornerTargetIso, asIso_hom, pullback.map, pullback.lift_snd, Category.comp_id]

/-- The actual relative matching map is the boundary pullback map, as a complete arrow. -/
def relativeMatchingArrowIso :
    Arrow.mk (ReedyStructure.matchingCorner R (resolutionMap α) (op j)) ≅
      Arrow.mk (boundaryCorner α j) := by
  refine Arrow.isoMk (Iso.refl _) (boundaryCornerTargetIso α G adj G' adj' j) ?_
  rw [Iso.refl_hom, Category.id_comp]
  change boundaryCorner α j = ReedyStructure.matchingCorner R (resolutionMap α) (op j) ≫
    (boundaryCornerTargetIso α G adj G' adj' j).hom
  apply pullback.hom_ext
  · calc
      _ = F.map ι∂ := pullback.lift_fst _ _ _
      _ = ReedyStructure.matchingMap R (resolution F) (op j) ≫
          (boundaryIso F G adj j).hom := (matchingMap_eq_boundary F G adj j).symm
      _ = (ReedyStructure.matchingCorner R (resolutionMap α) (op j) ≫ pullback.fst mα mY) ≫
          (boundaryIso F G adj j).hom :=
        congrArg (fun k => k ≫ (boundaryIso F G adj j).hom)
          (ReedyStructure.matchingCorner_fst R (resolutionMap α) (op j)).symm
      _ = _ := by rw [Category.assoc, ← boundaryCornerTargetIso_fst α G adj G' adj' j,
        ← Category.assoc]
  · calc
      _ = (resolutionMap α).app (op j) := pullback.lift_snd _ _ _
      _ = ReedyStructure.matchingCorner R (resolutionMap α) (op j) ≫ pullback.snd mα mY :=
        (ReedyStructure.matchingCorner_snd R (resolutionMap α) (op j)).symm
      _ = _ := by rw [← boundaryCornerTargetIso_snd α G adj G' adj' j, ← Category.assoc]

include G adj G' adj' in
/-- Any isomorphism-invariant class, in particular fibrations or trivial fibrations, may be
checked on the original boundary cotensor map. -/
theorem relativeMatchingCorner_mem_iff (P : MorphismProperty C) [P.RespectsIso] :
    P (ReedyStructure.matchingCorner R (resolutionMap α) (op j)) ↔ P (boundaryCorner α j) :=
  P.arrow_mk_iso_iff (relativeMatchingArrowIso α G adj G' adj' j)

end CategoryTheory.SimplicialCotensorMatching
