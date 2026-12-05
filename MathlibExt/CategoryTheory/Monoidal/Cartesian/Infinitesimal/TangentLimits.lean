/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Limits.Preserves.Limits
public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.Tangent

/-!
# Pointed tangent bundles of limits

For a pointed closed object `D` in a Cartesian monoidal category, the tangent bundle of
`lim F` is the arrow obtained by taking the limit of the tangent projections of `F`.
The total-space comparison is the right-adjoint comparison for `ihom D`, and the base
comparison is the identity of the same chosen limit `lim F`.
-/

@[expose] public section

noncomputable section

namespace CategoryTheory.PointedTangent

open Category Limits MonoidalCategory

universe w' w v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  {D : C} [Closed D] (zero : 𝟙_ C ⟶ D)
  {J : Type w} [Category.{w'} J]

/-- The tangent projections of `F` form a natural transformation `F ⋙ ihom D ⟶ F`,
whose component at `j` evaluates paths in `F.obj j` at `zero`. -/
@[simps]
def diagramProjection (F : J ⥤ C) : F ⋙ ihom D ⟶ F where
  app j := (projection zero).app (F.obj j)
  naturality _ _ f := (projection zero).naturality (F.map f)

/-- For a diagram `F` with a chosen limit, the arrow of its tangent projection is isomorphic
in `Arrow C` to the map from `lim (F ⋙ ihom D)` to `lim F` induced by the stagewise projections.
The forward total-space component is `preservesLimitIso (ihom D) F` and the base component
is the identity. The image limit exists because `ihom D` is a right adjoint. -/
@[simps! hom_left hom_right inv_left inv_right]
def bundleLimitIso (F : J ⥤ C) [HasLimit F] :
    Arrow.mk ((projection zero).app (limit F)) ≅ Arrow.mk (limMap (diagramProjection zero F)) :=
  Arrow.isoMk (preservesLimitIso (ihom D) F) (Iso.refl _) (by
    change (preservesLimitIso (ihom D) F).hom ≫ limMap (diagramProjection zero F) =
      (projection zero).app (limit F) ≫ 𝟙 (limit F)
    refine Eq.trans ?_ (Category.comp_id ((projection zero).app (limit F))).symm
    apply limit.hom_ext
    intro j
    simp only [Category.assoc, limMap_π, diagramProjection_app, preservesLimitIso_hom_π_assoc]
    exact (projection zero).naturality (limit.π F j))

/-- The forward total-space comparison at a stage `j` is the tangent map of the limit leg. -/
@[reassoc (attr := simp)]
theorem bundleLimitIso_hom_π (F : J ⥤ C) [HasLimit F] (j : J) :
    (bundleLimitIso zero F).hom.left ≫ limit.π (F ⋙ ihom D) j = (ihom D).map (limit.π F j) :=
  preservesLimitIso_hom_π _ _ _

/-- The inverse total-space comparison followed by the tangent map of a limit leg is the
corresponding leg of the limit of the tangent spaces. -/
@[reassoc (attr := simp)]
theorem bundleLimitIso_inv_π (F : J ⥤ C) [HasLimit F] (j : J) :
    (bundleLimitIso zero F).inv.left ≫ (ihom D).map (limit.π F j) = limit.π (F ⋙ ihom D) j :=
  preservesLimitIso_inv_π _ _ _

/-- The forward total-space comparison commutes with the maps on limits induced by a natural
transformation between diagrams of the same shape. The base component of the bundle comparison
is the identity on each base limit. -/
@[reassoc]
theorem bundleLimitIso_natural {F G : J ⥤ C} [HasLimit F] [HasLimit G] (τ : F ⟶ G) :
    (ihom D).map (limMap τ) ≫ (bundleLimitIso zero G).hom.left =
      (bundleLimitIso zero F).hom.left ≫ limMap (Functor.whiskerRight τ (ihom D)) := by
  apply limit.hom_ext
  intro j
  simp only [Category.assoc, bundleLimitIso_hom_π, bundleLimitIso_hom_π_assoc, ← Functor.map_comp,
    limMap_π, Functor.whiskerRight_app]

/-- The inverse total-space comparisons commute with the same maps of chosen limits. -/
theorem bundleLimitIso_inv_natural {F G : J ⥤ C} [HasLimit F] [HasLimit G] (τ : F ⟶ G) :
    limMap (Functor.whiskerRight τ (ihom D)) ≫ (bundleLimitIso zero G).inv.left =
      (bundleLimitIso zero F).inv.left ≫ (ihom D).map (limMap τ) := by
  change limMap (Functor.whiskerRight τ (ihom D)) ≫ (preservesLimitIso (ihom D) G).inv =
    (preservesLimitIso (ihom D) F).inv ≫ (ihom D).map (limMap τ)
  have h := bundleLimitIso_natural zero τ
  change (ihom D).map (limMap τ) ≫ (preservesLimitIso (ihom D) G).hom =
    (preservesLimitIso (ihom D) F).hom ≫ limMap (Functor.whiskerRight τ (ihom D)) at h
  apply (cancel_mono (preservesLimitIso (ihom D) G).hom).1
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, h, Iso.inv_hom_id_assoc]

end CategoryTheory.PointedTangent
