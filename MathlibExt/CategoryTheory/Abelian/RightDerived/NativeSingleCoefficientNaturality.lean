/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.NativeInjectiveSingleComputation
public import MathlibExt.Algebra.Homology.Embedding.NonnegativeExtensionCoefficientNaturality

/-!
# Original coefficients in the native injective single computation

The native injective-model and single-object homology computations preserve an arbitrary
natural transformation of additive coefficient functors. The comparison uses the original
bounded-below right-derived unit, the original extension coordinates and the original
ordinary right-derived coefficient component.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CategoryTheory.InjectiveResolution

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
variable [HasInjectiveResolutions C] [HasDerivedCategory C] [HasDerivedCategory D]
variable [EnoughInjectives C] {F G : C ⥤ D} [F.Additive] [G.Additive]

/-- The native original injective-model computation preserves a possibly
noninvertible coefficient transformation. -/
theorem nativeCocomplexComputation_coefficient
    (α : F ⟶ G) {X : C} (I : InjectiveResolution X) (n : ℕ) :
    (DerivedCategory.Plus.homologyFunctor D (n : ℤ)).map
        (α.rightDerivedFunctorPlus.app (DerivedCategory.Plus.Q.obj (nativeCocomplexPlus I))) ≫
        (nativeCocomplexComputation G I n).hom =
      (nativeCocomplexComputation F I n).hom ≫ (NatTrans.rightDerived α n).app X := by
  let K := nativeCocomplexPlus I
  let H := DerivedCategory.Plus.homologyFunctor D (n : ℤ)
  letI : IsIso (F.rightDerivedFunctorPlusUnit.app K) := isIso_unit_nativeCocomplex F I
  letI : IsIso (G.rightDerivedFunctorPlusUnit.app K) := isIso_unit_nativeCocomplex G I
  let uF := H.mapIso (asIso (F.rightDerivedFunctorPlusUnit.app K))
  let uG := H.mapIso (asIso (G.rightDerivedFunctorPlusUnit.app K))
  let cF := CochainComplex.Plus.homologyQIso (F.mapCochainComplexPlus.obj K) (n : ℤ)
  let cG := CochainComplex.Plus.homologyQIso (G.mapCochainComplexPlus.obj K) (n : ℤ)
  let aF := mapNonnegativeExtendHomologyIso F I.cocomplex n
  let aG := mapNonnegativeExtendHomologyIso G I.cocomplex n
  let rF := (I.isoRightDerivedObj F n).inv
  let rG := (I.isoRightDerivedObj G n).inv
  have hu := congrArg H.map
    (NatTrans.congr_app (NatTrans.rightDerivedFunctorPlus_fac α) K)
  simp only [Functor.map_comp] at hu
  change uF.hom ≫ H.map (α.rightDerivedFunctorPlus.app (DerivedCategory.Plus.Q.obj K)) =
    H.map (DerivedCategory.Plus.Q.map (α.mapCochainComplexPlus.app K)) ≫ uG.hom at hu
  have hu' : H.map (α.rightDerivedFunctorPlus.app (DerivedCategory.Plus.Q.obj K)) ≫ uG.inv =
      uF.inv ≫ H.map (DerivedCategory.Plus.Q.map (α.mapCochainComplexPlus.app K)) := by
    calc
      _ = uF.inv ≫ (uF.hom ≫
          H.map (α.rightDerivedFunctorPlus.app (DerivedCategory.Plus.Q.obj K))) ≫ uG.inv :=
        by simp [Category.assoc]
      _ = uF.inv ≫
          (H.map (DerivedCategory.Plus.Q.map (α.mapCochainComplexPlus.app K)) ≫ uG.hom) ≫
          uG.inv := by rw [hu]
      _ = _ := by simp [Category.assoc]
  have hc := CochainComplex.Plus.homologyQIso_hom_naturality
    (α.mapCochainComplexPlus.app K) (n : ℤ)
  have ha := mapNonnegativeExtendHomologyIso_coefficient α I.cocomplex n
  have hr : homologyMap ((NatTrans.mapHomologicalComplex α (ComplexShape.up ℕ)).app
      I.cocomplex) n ≫ rG = rF ≫ (NatTrans.rightDerived α n).app X := by
    simp [InjectiveResolution.rightDerived_app_eq α I n, rF, rG, Category.assoc]
  simp only [nativeCocomplexComputation, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom, Category.assoc]
  change _ ≫ uG.inv ≫ cG.hom ≫ aG.hom ≫ rG =
    uF.inv ≫ cF.hom ≫ aF.hom ≫ rF ≫ (NatTrans.rightDerived α n).app X
  calc
    _ = (uF.inv ≫ H.map (DerivedCategory.Plus.Q.map (α.mapCochainComplexPlus.app K))) ≫
        cG.hom ≫ aG.hom ≫ rG := by
      simpa only [Category.assoc] using congrArg (fun v => v ≫ cG.hom ≫ aG.hom ≫ rG) hu'
    _ = uF.inv ≫ (cF.hom ≫ homologyMap (α.mapCochainComplexPlus.app K).hom (n : ℤ)) ≫
        aG.hom ≫ rG := by
      simpa only [Category.assoc] using congrArg (fun v => uF.inv ≫ v ≫ aG.hom ≫ rG) hc
    _ = (uF.inv ≫ cF.hom) ≫ (aF.hom ≫
        homologyMap ((NatTrans.mapHomologicalComplex α (ComplexShape.up ℕ)).app
          I.cocomplex) n) ≫ rG := by
      simpa only [Category.assoc] using congrArg (fun v => (uF.inv ≫ cF.hom) ≫ v ≫ rG) ha
    _ = _ := by
      simpa only [Category.assoc] using congrArg (fun v => (uF.inv ≫ cF.hom ≫ aF.hom) ≫ v) hr

/-- The actual native single-object computation preserves the original ordinary
right-derived coefficient transformation. -/
theorem nativeSingleComputation_coefficient
    (α : F ⟶ G) {X : C} (I : InjectiveResolution X) (n : ℕ) :
    (DerivedCategory.Plus.homologyFunctor D (n : ℤ)).map
        (α.rightDerivedFunctorPlus.app ((DerivedCategory.Plus.singleFunctor C 0).obj X)) ≫
        (nativeSingleComputation G I n).hom =
      (nativeSingleComputation F I n).hom ≫ (NatTrans.rightDerived α n).app X := by
  let H := DerivedCategory.Plus.homologyFunctor D (n : ℤ)
  have h₁ := congrArg H.map (α.rightDerivedFunctorPlus.naturality (nativeSingleModelIso I).hom)
  simp only [Functor.map_comp] at h₁
  have h₂ := nativeCocomplexComputation_coefficient α I n
  change _ ≫ (H.map (G.rightDerivedFunctorPlus.map (nativeSingleModelIso I).hom) ≫
      (nativeCocomplexComputation G I n).hom) =
    (H.map (F.rightDerivedFunctorPlus.map (nativeSingleModelIso I).hom) ≫
      (nativeCocomplexComputation F I n).hom) ≫ _
  calc
    _ = (H.map (F.rightDerivedFunctorPlus.map (nativeSingleModelIso I).hom) ≫
        H.map (α.rightDerivedFunctorPlus.app
          (DerivedCategory.Plus.Q.obj (nativeCocomplexPlus I)))) ≫
        (nativeCocomplexComputation G I n).hom := by
      simpa only [Category.assoc] using congrArg
        (fun v => v ≫ (nativeCocomplexComputation G I n).hom) h₁.symm
    _ = _ := by
      simpa only [Category.assoc] using congrArg
        (fun v => H.map (F.rightDerivedFunctorPlus.map (nativeSingleModelIso I).hom) ≫ v) h₂

end CategoryTheory.InjectiveResolution
