/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SyntheticDifferentialGeometry.Affine.ReductionPresheaf

/-!
# Localizations of coreduced affine representables

Localizing the coordinate algebra of a coreduced affine representable again gives a
coreduced representable. At each test algebra, first lift the restriction of a reduced-stage
point to the original coordinates. Denominators are units because the nilradical is contained
in the Jacobson radical. The universal property of localization gives the unique lifted point.
-/

public noncomputable section

open CategoryTheory CommAlgCat Opposite

namespace SyntheticDifferentialGeometry.Affine

universe w

variable {A L : Type} [CommRing A] [CommRing L] [Algebra ℝ A] [Algebra ℝ L] [Algebra A L]
  [IsScalarTower ℝ A L] (M : Submonoid A) [hLoc : IsLocalization M L]
  [hA : IsIso (shapeUnit.app (uliftYoneda.{w}.obj (op (of ℝ A))))]

private abbrev stageUnit (B : CommAlgCat.{0} ℝ) :=
  (shapeUnit.app (uliftYoneda.{w}.obj (op (of ℝ A)))).app (op (op B))

private abbrev algebraInclusion : of ℝ A ⟶ of ℝ L := ofHom (IsScalarTower.toAlgHom ℝ A L)

private def baseLift (B : CommAlgCat.{0} ℝ) (g : of ℝ L ⟶ (reductionFunctor ℝ).obj B) :
    of ℝ A ⟶ B :=
  ((inv (stageUnit (A := A) B)) (ULift.up ((algebraInclusion (A := A) ≫ g).op))).down.unop

private theorem baseLift_comp_reduction (B : CommAlgCat.{0} ℝ)
    (g : of ℝ L ⟶ (reductionFunctor ℝ).obj B) :
    baseLift B g ≫ (reductionUnit ℝ).app B = algebraInclusion (A := A) ≫ g := by
  let Y : Presheaf.{w} := uliftYoneda.{w}.obj (op (of ℝ A))
  let U : Locusᵒᵖ := op (op B)
  let x : (infinitesimalShape.obj Y).obj U := ULift.up ((algebraInclusion (A := A) ≫ g).op)
  have h := ConcreteCategory.congr_hom (IsIso.inv_hom_id ((shapeUnit.app Y).app U)) x
  exact congrArg (fun y : (infinitesimalShape.obj Y).obj U ↦ y.down.unop) h

private theorem reductionUnit_isLocalHom (B : CommAlgCat.{0} ℝ) :
    IsLocalHom ((reductionUnit ℝ).app B).hom.toRingHom := by
  change IsLocalHom (Ideal.Quotient.mk (nilradical B))
  apply isLocalHom_of_le_jacobson
  change (⊥ : Ideal B).radical ≤ Ring.jacobson B
  rw [← Ideal.jacobson_bot]
  exact Ideal.radical_le_jacobson

private theorem baseLift_unit (B : CommAlgCat.{0} ℝ)
    (g : of ℝ L ⟶ (reductionFunctor ℝ).obj B) (s : M) :
    IsUnit (baseLift (A := A) B g s) := by
  have h := congrArg (fun f : of ℝ A ⟶ (reductionFunctor ℝ).obj B ↦ f s)
    (baseLift_comp_reduction (A := A) B g)
  change (reductionUnit ℝ).app B (baseLift (A := A) B g s) = g (algebraMap A L s) at h
  apply (reductionUnit_isLocalHom B).map_nonunit
  change IsUnit ((reductionUnit ℝ).app B (baseLift (A := A) B g s))
  rw [h]
  exact (IsLocalization.map_units L s).map g.hom

/-- The native localization lift of the unique lifted base point of a reduced-stage point. -/
def localizationPointLift (B : CommAlgCat.{0} ℝ) (g : of ℝ L ⟶ (reductionFunctor ℝ).obj B) :
    of ℝ L ⟶ B :=
  ofHom (IsLocalization.liftAlgHom (f := (baseLift (A := A) B g).hom) (baseLift_unit M B g))

/-- On a localized base coefficient, the lift evaluates the actual inverse base shape unit. -/
theorem localizationPointLift_algebraMap (B : CommAlgCat.{0} ℝ)
    (g : of ℝ L ⟶ (reductionFunctor ℝ).obj B) (a : A) :
    localizationPointLift M B g (algebraMap A L a) =
      ((inv ((shapeUnit.app (uliftYoneda.{w}.obj (op (of ℝ A)))).app (op (op B))))
        (ULift.up ((ofHom (IsScalarTower.toAlgHom ℝ A L) ≫ g).op))).down.unop a :=
  IsLocalization.lift_eq (baseLift_unit M B g) a

private theorem localizationPointLift_comp_reduction (B : CommAlgCat.{0} ℝ)
    (g : of ℝ L ⟶ (reductionFunctor ℝ).obj B) :
    localizationPointLift M B g ≫ (reductionUnit ℝ).app B = g := by
  apply CommAlgCat.hom_ext
  apply IsLocalization.algHom_ext M
  apply AlgHom.ext
  intro a
  change (reductionUnit ℝ).app B (localizationPointLift M B g (algebraMap A L a)) =
    g (algebraMap A L a)
  rw [localizationPointLift_algebraMap]
  exact congrArg (fun f : of ℝ A ⟶ (reductionFunctor ℝ).obj B ↦ f a)
    (baseLift_comp_reduction (A := A) B g)

include hLoc hA in
private theorem localization_reduction_injective (B : CommAlgCat.{0} ℝ)
    {f g : of ℝ L ⟶ B} (h : f ≫ (reductionUnit ℝ).app B = g ≫ (reductionUnit ℝ).app B) :
    f = g := by
  have hb := ((isIso_iff_bijective (stageUnit (A := A) B)).mp inferInstance).1
  have he : stageUnit (A := A) B (ULift.up ((algebraInclusion (A := A) ≫ f).op)) =
      stageUnit (A := A) B (ULift.up ((algebraInclusion (A := A) ≫ g).op)) := by
    change ULift.up (((algebraInclusion (A := A) ≫ f) ≫ (reductionUnit ℝ).app B).op) =
      ULift.up (((algebraInclusion (A := A) ≫ g) ≫ (reductionUnit ℝ).app B).op)
    rw [Category.assoc, Category.assoc, h]
  have hbase := congrArg (fun x ↦ x.down.unop) (hb he)
  apply CommAlgCat.hom_ext
  apply IsLocalization.algHom_ext M
  exact congrArg CommAlgCat.Hom.hom hbase

/-- Localization of a coreduced affine representable has invertible shape unit. The inverse at
 each stage is the native localization lift of the inverse shape unit on the base coordinates. -/
def localizationShapeUnitIso :
    uliftYoneda.{w}.obj (op (of ℝ L)) ≅
      infinitesimalShape.obj (uliftYoneda.{w}.obj (op (of ℝ L))) :=
  NatIso.ofComponents (fun U ↦
    { hom := (shapeUnit.app (uliftYoneda.{w}.obj (op (of ℝ L)))).app U
      inv := TypeCat.ofHom fun x ↦ ULift.up (localizationPointLift M U.unop.unop x.down.unop).op
      hom_inv_id := by
        apply ConcreteCategory.hom_ext
        intro x
        apply ULift.ext
        apply Quiver.Hom.unop_inj
        apply localization_reduction_injective M U.unop.unop
        exact localizationPointLift_comp_reduction M _ _
      inv_hom_id := by
        apply ConcreteCategory.hom_ext
        intro x
        apply ULift.ext
        apply Quiver.Hom.unop_inj
        exact localizationPointLift_comp_reduction M U.unop.unop x.down.unop })
    (fun f ↦ (shapeUnit.app (uliftYoneda.{w}.obj (op (of ℝ L)))).naturality f)

/-- The forward map is the actual affine presheaf shape unit, which postcomposes with reduction. -/
@[simp] theorem localizationShapeUnitIso_hom :
    (localizationShapeUnitIso (L := L) M).hom = shapeUnit.app _ := by
  unfold localizationShapeUnitIso
  rfl

/-- The inverse at a test algebra is the actual native localization lift of the base point. -/
theorem localizationShapeUnitIso_inv_app (B : CommAlgCat.{0} ℝ)
    (g : of ℝ L ⟶ (reductionFunctor ℝ).obj B) :
    ((localizationShapeUnitIso M).inv.app (op (op B)) (ULift.up g.op)).down.unop =
      localizationPointLift M B g := by
  unfold localizationShapeUnitIso
  rfl

end SyntheticDifferentialGeometry.Affine
