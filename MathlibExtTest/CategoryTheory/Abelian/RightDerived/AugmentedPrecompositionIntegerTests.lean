/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/

module

public import
  MathlibExt.CategoryTheory.Abelian.RightDerived.AugmentedResolutionComplexPrecomposition
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.Tactic

/-!
# Signed augmented comparisons across module universes

The integer module is coaugmented by the identity into its single complex. After universe
lift, the native comparison with the target single complex is followed by minus identity.
This sends the coefficient five to minus five and carries the mapped coaugmentation to the
negative coaugmentation. The augmented comparison therefore commutes with both the change
of complex and right-derived precomposition. Injective resolutions and preservation by
universe lift come from the native module instances.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor HomologicalComplex

namespace MathlibExtTest.AugmentedPrecompositionInteger

private abbrev C := ModuleCat.{0} ℤ
private abbrev D := ModuleCat.{1} ℤ
private abbrev V : C := ModuleCat.of ℤ ℤ
private abbrev U : C ⥤ D := ModuleCat.uliftFunctor.{1, 0, 0} ℤ
private abbrev B : D ⥤ D := 𝟭 D
private abbrev I := (CochainComplex.single₀ C).obj V
private abbrev K := (CochainComplex.single₀ D).obj (U.obj V)
private def α : U ≅ U ⋙ B := (Functor.rightUnitor U).symm

private def minus : U.obj V ≅ U.obj V where
  hom := -𝟙 _
  inv := -𝟙 _
  hom_inv_id := by simp
  inv_hom_id := by simp

private def kMinus : K ≅ K := (CochainComplex.single₀ D).mapIso minus
private def singleComparison : (U.mapHomologicalComplex (ComplexShape.up ℕ)).obj I ≅ K :=
  (HomologicalComplex.singleMapHomologicalComplex U (ComplexShape.up ℕ) 0).app V
private def e : (U.mapHomologicalComplex (ComplexShape.up ℕ)).obj I ≅ K :=
  singleComparison ≪≫ kMinus
private def ρ : K ⟶ (U.mapHomologicalComplex (ComplexShape.up ℕ)).obj I :=
  singleComparison.inv ≫ (U.mapHomologicalComplex (ComplexShape.up ℕ)).map (𝟙 I)
private def κ : K ⟶ K := kMinus.hom

private instance : IsIso κ := by
  change IsIso kMinus.hom
  infer_instance

private instance : IsIso ρ := by
  dsimp only [ρ]
  infer_instance

private theorem augmentation_equation : ρ ≫ e.hom = κ := by
  change (singleComparison.inv ≫ (U.mapHomologicalComplex (ComplexShape.up ℕ)).map (𝟙 I)) ≫
    (singleComparison.hom ≫ kMinus.hom) = kMinus.hom
  rw [CategoryTheory.Functor.map_id, Category.comp_id, ← Category.assoc,
    Iso.inv_hom_id, Category.id_comp]

private def zeroCoordinate : K.homology 0 ≅ U.obj V :=
  singleObjHomologySelfIso (ComplexShape.up ℕ) 0 (U.obj V)
private def negativeCoordinate : U.obj V ⟶ U.obj V :=
  zeroCoordinate.inv ≫ homologyMap kMinus.hom 0 ≫ zeroCoordinate.hom

private theorem negativeCoordinate_eq : negativeCoordinate = minus.hom := by
  have h : homologyMap kMinus.hom 0 ≫ zeroCoordinate.hom =
      zeroCoordinate.hom ≫ minus.hom :=
    singleObjHomologySelfIso_hom_naturality (ComplexShape.up ℕ) 0 minus.hom
  exact (congrArg (fun f => zeroCoordinate.inv ≫ f) h).trans (by
    rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp])

example : (negativeCoordinate.hom (ULift.up (5 : ℤ))).down = (-5 : ℤ) := by
  rw [negativeCoordinate_eq]
  change -((5 : ℤ)) = -5
  rfl

example : negativeCoordinate.hom (ULift.up (5 : ℤ)) ≠ 0 := by
  intro h
  have hz : (negativeCoordinate.hom (ULift.up (5 : ℤ))).down = 0 := congrArg ULift.down h
  have hv := negativeCoordinate_eq
  rw [hv] at hz
  change (-5 : ℤ) = 0 at hz
  norm_num at hz

example : ρ ≫ e.hom = κ := augmentation_equation

example : ((CochainComplex.single₀ D).obj (U.obj V)).homology 0 ≅ U.obj V :=
  zeroCoordinate

example : HomologicalComplex.homologyMap
      ((B.mapHomologicalComplex (ComplexShape.up ℕ)).map e.hom) 0 ≫
      B.augmentedResolutionToRightDerivedHom K κ 0 =
    B.augmentedResolutionToRightDerivedHom
      ((U.mapHomologicalComplex (ComplexShape.up ℕ)).obj I) ρ 0 :=
  B.augmentedResolutionToRightDerivedHom_iso ρ κ e augmentation_equation 0

example : HomologicalComplex.homologyMap
      ((((Functor.mapHomologicalComplexCompIso α.symm (ComplexShape.up ℕ)).app I).symm ≪≫
        (B.mapHomologicalComplex (ComplexShape.up ℕ)).mapIso e).hom) 0 ≫
      B.augmentedResolutionToRightDerivedHom K κ 0 =
    U.augmentedResolutionToRightDerivedHom I (𝟙 I) 0 ≫
      (rightDerivedPrecompIsoOfIso U B α 0).hom.app V :=
  augmentedComplexPrecomposition_of_augmentation U B α I (𝟙 I)
    K κ e augmentation_equation 0

example : ((HomologicalComplex.singleMapHomologicalComplex U (ComplexShape.up ℕ) 0).inv.app V ≫
      (U.mapHomologicalComplex (ComplexShape.up ℕ)).map (𝟙 I)) ≫
      (U.mapHomologicalComplex (ComplexShape.up ℕ)).map
        (augmentedResolutionComparison I (𝟙 I)).val =
    (U.mapInjectiveResolution (injectiveResolution V)).ι :=
  U.map_augmentedResolutionComparison I (𝟙 I) (injectiveResolution V)
    (augmentedResolutionComparison I (𝟙 I)).val
    (augmentedResolutionComparison I (𝟙 I)).property

example : U.augmentedResolutionToRightDerivedHom I (𝟙 I) 0 ≫
      (rightDerivedPrecompIsoOfIso U B α 0).hom.app V =
    HomologicalComplex.homologyMap
      ((NatTrans.mapHomologicalComplex α.hom (ComplexShape.up ℕ)).app I) 0 ≫
      HomologicalComplex.homologyMap
        (((Functor.mapHomologicalComplexCompIso (Iso.refl (U ⋙ B))
          (ComplexShape.up ℕ)).app I).inv) 0 ≫
      B.augmentedResolutionToRightDerivedHom
        ((U.mapHomologicalComplex (ComplexShape.up ℕ)).obj I) ρ 0 :=
  U.augmentedResolutionToRightDerivedHom_precomposition B α I (𝟙 I) 0

end MathlibExtTest.AugmentedPrecompositionInteger
