/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/

module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.AugmentedResolutionValueNaturality
public import MathlibExt.CategoryTheory.Abelian.RightDerived.ExactPrecompositionZero
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.Tactic

/-!
# A computed augmented value under source and coefficient maps

The original signed universe-lift model supplies the actual complex identification
and negative coaugmentation. A canonical coaugmentation class of value five is
transported back to the source, then transported forward, multiplied by two on
coefficients and by three on the source object. Its recovered derived value is thirty.

The naturality assertion is in arbitrary degree. The constructed nonzero class and
the numerical value are in degree zero; no nonzero class in every degree is asserted.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor HomologicalComplex

namespace MathlibExtTest.AugmentedResolutionValueNaturality

private abbrev C := ModuleCat.{0} ℤ
private abbrev D := ModuleCat.{1} ℤ
private abbrev Ab := AddCommGrpCat.{1}
private abbrev V : C := ModuleCat.of ℤ ℤ
private abbrev U : C ⥤ D := ModuleCat.uliftFunctor.{1, 0, 0} ℤ
private abbrev B : D ⥤ Ab := forget₂ D Ab
private abbrev P : C ⥤ Ab := U ⋙ B
private abbrev I := (CochainComplex.single₀ C).obj V
private abbrev K := (CochainComplex.single₀ D).obj (U.obj V)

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
private abbrev κ : K ⟶ K := kMinus.hom

private theorem augmentation_equation :
    ((HomologicalComplex.singleMapHomologicalComplex U (ComplexShape.up ℕ) 0).inv.app V ≫
      (U.mapHomologicalComplex (ComplexShape.up ℕ)).map (𝟙 I)) ≫ e.hom = κ := by
  change (singleComparison.inv ≫ (U.mapHomologicalComplex (ComplexShape.up ℕ)).map (𝟙 I)) ≫
    (singleComparison.hom ≫ kMinus.hom) = kMinus.hom
  rw [CategoryTheory.Functor.map_id, Category.comp_id, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

private def sourceMapThree : V ⟶ V := (3 : ℤ) • 𝟙 V
private def targetMapThree : K ⟶ K :=
  (CochainComplex.single₀ D).map (U.map sourceMapThree)

private theorem target_augmentation_square :
    κ ≫ targetMapThree = (CochainComplex.single₀ D).map (U.map sourceMapThree) ≫ κ := by
  change (CochainComplex.single₀ D).map minus.hom ≫
      (CochainComplex.single₀ D).map (U.map sourceMapThree) =
    (CochainComplex.single₀ D).map (U.map sourceMapThree) ≫
      (CochainComplex.single₀ D).map minus.hom
  rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
  congr 1
  change (-𝟙 (U.obj V)) ≫ U.map sourceMapThree = U.map sourceMapThree ≫ (-𝟙 (U.obj V))
  simp only [Preadditive.neg_comp, Preadditive.comp_neg, Category.id_comp, Category.comp_id]

private def coefficientTwo : B ⟶ B where
  app X := (2 : ℤ) • 𝟙 (B.obj X)
  naturality {X Y} f := by
    change B.map f ≫ ((2 : ℤ) • 𝟙 (B.obj Y)) = ((2 : ℤ) • 𝟙 (B.obj X)) ≫ B.map f
    simp only [Preadditive.comp_zsmul, Preadditive.zsmul_comp,
      Category.comp_id, Category.id_comp]

private abbrev sourceHomology (n : ℕ) : Ab :=
  ((P.mapHomologicalComplex (ComplexShape.up ℕ)).obj I).homology n
private abbrev targetHomology (n : ℕ) : Ab :=
  ((B.mapHomologicalComplex (ComplexShape.up ℕ)).obj K).homology n
private def transportIso (n : ℕ) : sourceHomology n ≅ targetHomology n :=
  (HomologicalComplex.homologyFunctor Ab (ComplexShape.up ℕ) n).mapIso
    (((Functor.mapHomologicalComplexCompIso (Iso.refl P).symm
        (ComplexShape.up ℕ)).app I).symm ≪≫
      (B.mapHomologicalComplex (ComplexShape.up ℕ)).mapIso e)

/-- The actual maps and original augmentation equation consume the all-degree
value-naturality API. The nonzero fixture below has its separate degree-zero claim. -/
example (n : ℕ) (z : sourceHomology n) :
    (B.augmentedResolutionToRightDerivedHom K κ n)
      (HomologicalComplex.homologyMap
        ((B.mapHomologicalComplex (ComplexShape.up ℕ)).map targetMapThree) n
        (HomologicalComplex.homologyMap
          ((NatTrans.mapHomologicalComplex coefficientTwo (ComplexShape.up ℕ)).app K) n
          ((transportIso n).hom z))) =
    (B.rightDerived n).map (U.map sourceMapThree)
      ((NatTrans.rightDerived coefficientTwo n).app (U.obj V)
        ((P.augmentedResolutionToRightDerivedHom I (𝟙 I) n ≫
          (rightDerivedPrecompIsoOfIso U B (Iso.refl P) n).hom.app V) z)) :=
  augmentedComparisonComputedValue_source_naturality U (Iso.refl P) coefficientTwo
    sourceMapThree I (𝟙 I) K κ e
    augmentation_equation K κ targetMapThree target_augmentation_square n z

private def targetClassMap : B.obj (U.obj V) ⟶ targetHomology 0 :=
  B.mappedCoaugmentationCycle K κ ≫
    ((B.mapHomologicalComplex (ComplexShape.up ℕ)).obj K).homologyπ 0
private def recovery : targetHomology 0 ⟶ B.obj (U.obj V) :=
  B.augmentedResolutionToRightDerivedHom K κ 0 ≫ B.rightDerivedZeroIsoSelf.hom.app (U.obj V)

private theorem targetClassMap_recovery : targetClassMap ≫ recovery = 𝟙 (B.obj (U.obj V)) := by
  have h : targetClassMap ≫ B.augmentedResolutionToRightDerivedHom K κ 0 =
      B.toRightDerivedZero.app (U.obj V) :=
    (Category.assoc _ _ _).trans (B.augmentedResolutionToRightDerivedHom_coaugmentation K κ)
  change targetClassMap ≫ (B.augmentedResolutionToRightDerivedHom K κ 0 ≫
    B.rightDerivedZeroIsoSelf.hom.app (U.obj V)) = 𝟙 _
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun f => f ≫ B.rightDerivedZeroIsoSelf.hom.app (U.obj V)) h).trans
      (B.rightDerivedZeroIsoSelf_inv_hom_id_app (U.obj V)))

private theorem recover_targetClass (x : B.obj (U.obj V)) : recovery (targetClassMap x) = x :=
  congrArg (fun f : B.obj (U.obj V) ⟶ B.obj (U.obj V) => f x) targetClassMap_recovery

private def initialClass : sourceHomology 0 :=
  (transportIso 0).inv (targetClassMap (ULift.up (5 : ℤ)))

private theorem initial_transport :
    (transportIso 0).hom initialClass = targetClassMap (ULift.up (5 : ℤ)) :=
  congrArg (fun f : targetHomology 0 ⟶ targetHomology 0 =>
    f (targetClassMap (ULift.up (5 : ℤ)))) (transportIso 0).inv_hom_id

private theorem initialClass_nonzero : initialClass ≠ 0 := by
  intro h
  have hz := congrArg (fun z : sourceHomology 0 => recovery ((transportIso 0).hom z)) h
  have hr : recovery ((transportIso 0).hom initialClass) = ULift.up (5 : ℤ) :=
    (congrArg recovery initial_transport).trans (recover_targetClass _)
  have hzero : recovery ((transportIso 0).hom (0 : sourceHomology 0)) = 0 :=
    (congrArg recovery (transportIso 0).hom.hom.map_zero).trans recovery.hom.map_zero
  have hf := congrArg ULift.down (hr.symm.trans (hz.trans hzero))
  change (5 : ℤ) = 0 at hf
  norm_num at hf

private theorem coefficientTwo_homology (n : ℕ) :
    HomologicalComplex.homologyMap
        ((NatTrans.mapHomologicalComplex coefficientTwo (ComplexShape.up ℕ)).app K) n =
      (2 : ℤ) • 𝟙 (targetHomology n) := by
  have h : (NatTrans.mapHomologicalComplex coefficientTwo (ComplexShape.up ℕ)).app K =
      (2 : ℤ) • 𝟙 ((B.mapHomologicalComplex (ComplexShape.up ℕ)).obj K) := by
    ext j
    rfl
  change (HomologicalComplex.homologyFunctor Ab (ComplexShape.up ℕ) n).map _ = _
  rw [h, CategoryTheory.Functor.map_zsmul, CategoryTheory.Functor.map_id]

private theorem targetMapThree_eq : targetMapThree = (3 : ℤ) • 𝟙 K := by
  change (CochainComplex.single₀ D).map (U.map ((3 : ℤ) • 𝟙 V)) = _
  rw [CategoryTheory.Functor.map_zsmul, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_zsmul, CategoryTheory.Functor.map_id]

private theorem targetMapThree_homology (n : ℕ) :
    HomologicalComplex.homologyMap
        ((B.mapHomologicalComplex (ComplexShape.up ℕ)).map targetMapThree) n =
      (3 : ℤ) • 𝟙 (targetHomology n) := by
  change (HomologicalComplex.homologyFunctor Ab (ComplexShape.up ℕ) n).map
    ((B.mapHomologicalComplex (ComplexShape.up ℕ)).map targetMapThree) = _
  rw [targetMapThree_eq, CategoryTheory.Functor.map_zsmul, CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_zsmul, CategoryTheory.Functor.map_id]

private def computedValue : (B.rightDerived 0).obj (U.obj V) :=
  (B.augmentedResolutionToRightDerivedHom K κ 0)
    (HomologicalComplex.homologyMap
      ((B.mapHomologicalComplex (ComplexShape.up ℕ)).map targetMapThree) 0
      (HomologicalComplex.homologyMap
        ((NatTrans.mapHomologicalComplex coefficientTwo (ComplexShape.up ℕ)).app K) 0
        ((transportIso 0).hom initialClass)))

private theorem recovered_computedValue :
    ((B.rightDerivedZeroIsoSelf.hom.app (U.obj V)) computedValue).down = (30 : ℤ) := by
  change (recovery (HomologicalComplex.homologyMap
    ((B.mapHomologicalComplex (ComplexShape.up ℕ)).map targetMapThree) 0
    (HomologicalComplex.homologyMap
      ((NatTrans.mapHomologicalComplex coefficientTwo (ComplexShape.up ℕ)).app K) 0
      ((transportIso 0).hom initialClass)))).down = _
  rw [initial_transport, targetMapThree_homology, coefficientTwo_homology]
  change (recovery ((3 : ℤ) • ((2 : ℤ) • targetClassMap (ULift.up (5 : ℤ))))).down = _
  rw [recovery.hom.map_zsmul, recovery.hom.map_zsmul, recover_targetClass]
  change (3 : ℤ) * (2 * 5) = 30
  norm_num

example : initialClass ≠ 0 := initialClass_nonzero
example : ((B.rightDerivedZeroIsoSelf.hom.app (U.obj V)) computedValue).down = (30 : ℤ) :=
  recovered_computedValue

example : computedValue ≠ 0 := by
  intro h
  have hz : ((B.rightDerivedZeroIsoSelf.hom.app (U.obj V)) computedValue).down = 0 := by
    rw [h, map_zero]
    rfl
  have hf : (30 : ℤ) = 0 := recovered_computedValue.symm.trans hz
  norm_num at hf

end MathlibExtTest.AugmentedResolutionValueNaturality
