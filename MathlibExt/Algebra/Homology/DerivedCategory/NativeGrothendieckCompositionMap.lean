/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.NativeGrothendieckFiveTerm
public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusSingleComparison

/-!
# The original Grothendieck composition comparison map

A native injective resolution of the original object represents its first
right-derived image. The unit of the second right-derived functor on the
actual coefficient complex then gives a canonical map from R^n(GF) to
cohomology of the original iterated derived image. Neither the comparison
nor its inverse is supplied as an input. The acyclic-resolution theorem
needed to prove this map invertible remains a separate source obligation.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Functor

universe uC vC wC uD vD wD uA vA wA

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [HasDerivedCategory.{wC} C] [EnoughInjectives C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  [HasDerivedCategory.{wD} D] [EnoughInjectives D]
  {A : Type uA} [Category.{vA} A] [Abelian A] [HasDerivedCategory.{wA} A]
  (F : C ⥤ D) [F.Additive] (G : D ⥤ A) [G.Additive]

/-- **Original injective-resolution model of the first derived image.**
The native singleton-resolution Iso and the actual first unit identify
R+F(X[0]) with the derived image of F applied to that same resolution.

Source: derived here. -/
def nativeFirstDerivedSingleResolutionIso :
    DerivedCategory.Plus.singleFunctor C 0 ⋙ F.rightDerivedFunctorPlus ≅
      RightDerivedFunctorPlusSingle.resPlus ⋙ F.mapHomotopyCategoryPlus ⋙
        DerivedCategory.Plus.Qh :=
  isoWhiskerRight RightDerivedFunctorPlusSingle.singleIsoResPlusQh F.rightDerivedFunctorPlus ≪≫
    Functor.associator _ _ _ ≪≫ (RightDerivedFunctorPlusSingle.resDerivedIso F).symm

/-- **Same first coefficient complex.** The model is F applied to the
actual native injective resolution of the original object.

Source: derived here. -/
abbrev nativeGrothendieckFirstCoefficientModel (X : C) : HomotopyCategory.Plus D :=
  F.mapHomotopyCategoryPlus.obj (RightDerivedFunctorPlusSingle.resPlus.obj X)

/-- **Iterated target on the same model.** Map the earned first-resolution
Iso through the second right-derived functor and ordinary degree-n homology.

Source: derived here. -/
def nativeGrothendieckIteratedTargetModelIso (X : C) (n : ℤ) :
    nativeGrothendieckFiveTermTarget F G X n ≅
      (DerivedCategory.Plus.homologyFunctor A n).obj
        (G.rightDerivedFunctorPlus.obj
          (DerivedCategory.Plus.Qh.obj (nativeGrothendieckFirstCoefficientModel F X))) :=
  (DerivedCategory.Plus.homologyFunctor A n).mapIso
    (G.rightDerivedFunctorPlus.mapIso ((F.nativeFirstDerivedSingleResolutionIso).app X))

/-- **Ordinary composition on its original resolution.** The existing
ordinary/Plus comparison and native first-unit model read R^n(GF)(X) on
the coefficient complex (GF)(I_X), for the same original resolution I_X.

Source: derived here. -/
def nativeGrothendieckOrdinaryCompositionModelIso (X : C) (n : ℕ) :
    ((F ⋙ G).rightDerived n).obj X ≅
      (DerivedCategory.Plus.homologyFunctor A (n : ℤ)).obj
        (DerivedCategory.Plus.Qh.obj
          ((F ⋙ G).mapHomotopyCategoryPlus.obj
            (RightDerivedFunctorPlusSingle.resPlus.obj X))) :=
  (RightDerivedFunctorPlusSingle.rightDerivedIso (F ⋙ G) n).app X ≪≫
    (DerivedCategory.Plus.homologyFunctor A (n : ℤ)).mapIso
      (((F ⋙ G).nativeFirstDerivedSingleResolutionIso).app X)

/-- **Actual coefficient-composition model.** The native homotopy-category
composition Iso identifies (GF)(I_X) with G(F(I_X)).

Source: derived here. -/
def nativeGrothendieckCoefficientModelCompIso (X : C) :
    (F ⋙ G).mapHomotopyCategoryPlus.obj
        (RightDerivedFunctorPlusSingle.resPlus.obj X) ≅
      G.mapHomotopyCategoryPlus.obj (nativeGrothendieckFirstCoefficientModel F X) :=
  ((Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (F ⋙ G))).app
    (RightDerivedFunctorPlusSingle.resPlus.obj X)).symm

/-- **Actual second unit on the coefficient model.** This is the native
unit on F(I_X), read in degree n. No model or unit Iso is assumed.

Source: derived here. -/
abbrev nativeGrothendieckSecondUnitModelMap (X : C) (n : ℤ) :
    (DerivedCategory.Plus.homologyFunctor A n).obj
        (DerivedCategory.Plus.Qh.obj
          (G.mapHomotopyCategoryPlus.obj (nativeGrothendieckFirstCoefficientModel F X))) ⟶
      (DerivedCategory.Plus.homologyFunctor A n).obj
        (G.rightDerivedFunctorPlus.obj
          (DerivedCategory.Plus.Qh.obj (nativeGrothendieckFirstCoefficientModel F X))) :=
  (DerivedCategory.Plus.homologyFunctor A n).map
    (G.rightDerivedFunctorPlusUnith.app (nativeGrothendieckFirstCoefficientModel F X))

/-- **Canonical ordinary-composition comparison.** The map from R^n(GF)(X)
to the original iterated ordinary target is the original second unit,
conjugated only by the earned native model Isos.

Source: derived here. -/
def nativeGrothendieckOrdinaryCompositionComparison (X : C) (n : ℕ) :
    ((F ⋙ G).rightDerived n).obj X ⟶
      nativeGrothendieckFiveTermTarget F G X (n : ℤ) :=
  (nativeGrothendieckOrdinaryCompositionModelIso F G X n).hom ≫
    (DerivedCategory.Plus.homologyFunctor A (n : ℤ)).map
      (DerivedCategory.Plus.Qh.map (nativeGrothendieckCoefficientModelCompIso F G X).hom) ≫
    nativeGrothendieckSecondUnitModelMap F G X (n : ℤ) ≫
    (nativeGrothendieckIteratedTargetModelIso F G X (n : ℤ)).inv

/-- **Original second-unit characteristic.** After the actual target model
Iso, the composition comparison is precisely the original second unit.

Source: derived here. -/
@[reassoc]
theorem nativeGrothendieckOrdinaryCompositionComparison_model
    (X : C) (n : ℕ) :
    nativeGrothendieckOrdinaryCompositionComparison F G X n ≫
        (nativeGrothendieckIteratedTargetModelIso F G X (n : ℤ)).hom =
      (nativeGrothendieckOrdinaryCompositionModelIso F G X n).hom ≫
        (DerivedCategory.Plus.homologyFunctor A (n : ℤ)).map
          (DerivedCategory.Plus.Qh.map (nativeGrothendieckCoefficientModelCompIso F G X).hom) ≫
        nativeGrothendieckSecondUnitModelMap F G X (n : ℤ) := by
  simp only [nativeGrothendieckOrdinaryCompositionComparison, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

end CategoryTheory.Functor
