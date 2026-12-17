/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.SingletonResolutionCoefficientNaturality
public import MathlibExt.Algebra.Homology.DerivedCategory.InjectiveResolutionCoefficientReaders
public import MathlibExt.Algebra.Homology.DerivedCategory.GrothendieckOrdinaryCompositionIso
public import MathlibExt.Algebra.Homology.DerivedCategory.CompositionCoefficientModels

/-!
# Coefficient squares of the computed Grothendieck models

The ordinary and iterated target charts of the Grothendieck comparison
are computed on the same chosen resolution. Their coefficient squares
follow from the existing singleton comparison and native unit, with no
model Iso supplied as an input. The first coefficient functor is fixed;
the transformation acts on the second coefficient \(G\to G'\).
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits

namespace CategoryTheory.Functor

universe uC vC wC uD vD wD uA vA wA

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [HasDerivedCategory.{wC} C] [EnoughInjectives C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]

/-- **Coefficient square of the computed ordinary singleton model.**
The ordinary comparison followed by the same resolution model commutes
with \(\alpha:F\to G\) in every natural degree.

Source: derived here. -/
@[reassoc]
theorem ordinarySingleResolutionModel_coefficient_naturality
    {F G : C ⥤ D} [F.Additive] [G.Additive] (α : F ⟶ G) (n : ℕ) (X : C) :
    (α.rightDerived n).app X ≫
        ((RightDerivedFunctorPlusSingle.rightDerivedIso G n).app X ≪≫
          (DerivedCategory.Plus.homologyFunctor D (n : ℤ)).mapIso
            ((G.nativeFirstDerivedSingleResolutionIso).app X)).hom =
      ((RightDerivedFunctorPlusSingle.rightDerivedIso F n).app X ≪≫
          (DerivedCategory.Plus.homologyFunctor D (n : ℤ)).mapIso
            ((F.nativeFirstDerivedSingleResolutionIso).app X)).hom ≫
        (DerivedCategory.Plus.homologyFunctor D (n : ℤ)).map
          (DerivedCategory.Plus.Qh.map
            (α.mapHomotopyCategoryPlus.app (RightDerivedFunctorPlusSingle.resPlus.obj X))) := by
  let H := DerivedCategory.Plus.homologyFunctor D (n : ℤ)
  let eF := (RightDerivedFunctorPlusSingle.rightDerivedIso F n).app X
  let eG := (RightDerivedFunctorPlusSingle.rightDerivedIso G n).app X
  let mF := H.mapIso ((F.nativeFirstDerivedSingleResolutionIso).app X)
  let mG := H.mapIso ((G.nativeFirstDerivedSingleResolutionIso).app X)
  have h₁ : (α.rightDerived n).app X ≫ eG.hom =
      eF.hom ≫ H.map (α.rightDerivedFunctorPlus.app
        ((DerivedCategory.Plus.singleFunctor C 0).obj X)) :=
    rightDerivedFunctorPlusSingleComparison_coefficient_naturality α n X
  have h₂ := congrArg H.map (nativeFirstDerivedSingleResolutionIso_coefficient_naturality α X)
  simp only [Functor.map_comp] at h₂
  change (α.rightDerived n).app X ≫ (eG ≪≫ mG).hom = (eF ≪≫ mF).hom ≫ _
  calc
    _ = ((α.rightDerived n).app X ≫ eG.hom) ≫ mG.hom := by
      simp only [Iso.trans_hom, Category.assoc]
    _ = (eF.hom ≫ H.map (α.rightDerivedFunctorPlus.app
        ((DerivedCategory.Plus.singleFunctor C 0).obj X))) ≫ mG.hom := by rw [h₁]
    _ = eF.hom ≫ (mF.hom ≫ H.map (DerivedCategory.Plus.Qh.map
        (α.mapHomotopyCategoryPlus.app (RightDerivedFunctorPlusSingle.resPlus.obj X)))) := by
      rw [Category.assoc]
      change eF.hom ≫ (H.map (α.rightDerivedFunctorPlus.app
        ((DerivedCategory.Plus.singleFunctor C 0).obj X)) ≫
        H.map ((G.nativeFirstDerivedSingleResolutionIso).hom.app X)) = _
      rw [h₂]
    _ = _ := by simp only [Iso.trans_hom, Category.assoc]

variable [EnoughInjectives D]
  {A : Type uA} [Category.{vA} A] [Abelian A] [HasDerivedCategory.{wA} A]
  (F : C ⥤ D) [F.Additive] {G G' : D ⥤ A} [G.Additive] [G'.Additive]

/-- **Ordinary composite-model coefficient square.** The current
\(R^n(GF)(X)\) chart commutes with \(F\tau\) on the same resolution.

Source: derived here. -/
@[reassoc]
theorem nativeGrothendieckOrdinaryCompositionModelIso_coefficient_naturality
    (τ : G ⟶ G') (X : C) (n : ℕ) :
    ((whiskerLeft F τ).rightDerived n).app X ≫
        (nativeGrothendieckOrdinaryCompositionModelIso F G' X n).hom =
      (nativeGrothendieckOrdinaryCompositionModelIso F G X n).hom ≫
        (DerivedCategory.Plus.homologyFunctor A (n : ℤ)).map
          (DerivedCategory.Plus.Qh.map
            ((whiskerLeft F τ).mapHomotopyCategoryPlus.app
              (RightDerivedFunctorPlusSingle.resPlus.obj X))) := by
  simpa only [nativeGrothendieckOrdinaryCompositionModelIso] using
    ordinarySingleResolutionModel_coefficient_naturality (whiskerLeft F τ) n X

/-- **Coefficient-composition chart square.** The original chart
\((GF)(I_X)\cong G(F(I_X))\) commutes with the same coefficient
transformation \(\tau\), including its native homotopy quotient maps.

Source: derived here. -/
@[reassoc]
theorem nativeGrothendieckCoefficientModelCompIso_coefficient_naturality
    (τ : G ⟶ G') (X : C) (n : ℤ) :
    (DerivedCategory.Plus.homologyFunctor A n).map
        (DerivedCategory.Plus.Qh.map
          ((whiskerLeft F τ).mapHomotopyCategoryPlus.app
            (RightDerivedFunctorPlusSingle.resPlus.obj X))) ≫
        (DerivedCategory.Plus.homologyFunctor A n).map
          (DerivedCategory.Plus.Qh.map (nativeGrothendieckCoefficientModelCompIso F G' X).hom) =
      (DerivedCategory.Plus.homologyFunctor A n).map
          (DerivedCategory.Plus.Qh.map (nativeGrothendieckCoefficientModelCompIso F G X).hom) ≫
        (DerivedCategory.Plus.homologyFunctor A n).map
          (DerivedCategory.Plus.Qh.map
            (τ.mapHomotopyCategoryPlus.app (nativeGrothendieckFirstCoefficientModel F X))) := by
  have h := mapHomotopyCategoryPlusCompIso_inv_coefficient_naturality F τ
    (RightDerivedFunctorPlusSingle.resPlus.obj X)
  simpa only [nativeGrothendieckCoefficientModelCompIso, Iso.symm_hom,
    nativeGrothendieckFirstCoefficientModel, Functor.map_comp] using
    congrArg (DerivedCategory.Plus.homologyFunctor A n).map
      (congrArg DerivedCategory.Plus.Qh.map h)

/-- **Iterated target-model coefficient square.** The original target
chart commutes with \(R^+\tau\), before and after the computed first model.

Source: derived here. -/
@[reassoc]
theorem nativeGrothendieckIteratedTargetModelIso_coefficient_naturality
    (τ : G ⟶ G') (X : C) (n : ℤ) :
    (DerivedCategory.Plus.homologyFunctor A n).map
        (τ.rightDerivedFunctorPlus.app
          (F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor C 0).obj X))) ≫
        (nativeGrothendieckIteratedTargetModelIso F G' X n).hom =
      (nativeGrothendieckIteratedTargetModelIso F G X n).hom ≫
        (DerivedCategory.Plus.homologyFunctor A n).map
          (τ.rightDerivedFunctorPlus.app
            (DerivedCategory.Plus.Qh.obj (nativeGrothendieckFirstCoefficientModel F X))) := by
  simpa only [nativeGrothendieckIteratedTargetModelIso, Functor.mapIso_hom, Functor.map_comp] using
    congrArg (DerivedCategory.Plus.homologyFunctor A n).map
      (τ.rightDerivedFunctorPlus.naturality
        ((F.nativeFirstDerivedSingleResolutionIso).hom.app X)).symm

end CategoryTheory.Functor
