/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.GrothendieckAcyclicSecondUnit

/-!
# Ordinary derived composition through the acyclic second unit

The canonical comparison from \(R^n(GF)(X)\) to
\(H^n(R^+G(R^+F(X[0])))\) is an Iso when \(F\) sends injectives to
\(G\)-acyclic objects and \(G\) is left exact. Its forward map is the
previously defined comparison through the same resolution \(I_X\).
Functorial model Isos and the native second unit also give source naturality.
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

/-- **Ordinary resolution model as a natural Iso.** The same injective
resolution computes \(R^n(GF)\), with the parentheses needed for applying
the coefficient-composition Iso and the native second unit.

Source: derived here. -/
def nativeGrothendieckOrdinaryCompositionModelNatIso (n : ℕ) :
    (F ⋙ G).rightDerived n ≅
      (RightDerivedFunctorPlusSingle.resPlus ⋙ (F ⋙ G).mapHomotopyCategoryPlus) ⋙
        (DerivedCategory.Plus.Qh ⋙ DerivedCategory.Plus.homologyFunctor A (n : ℤ)) :=
  (RightDerivedFunctorPlusSingle.rightDerivedIso (F ⋙ G) n) ≪≫
    (associator _ _ _).symm ≪≫
    isoWhiskerRight ((F ⋙ G).nativeFirstDerivedSingleResolutionIso) _ ≪≫
    associator _ _ _ ≪≫ isoWhiskerLeft _ (associator _ _ _) ≪≫
    (associator _ _ _).symm

/-- **Coefficient-composition model as a natural Iso.** The source is
\((GF)(I_X)\); the target is \(G(F(I_X))\), in the homotopy quotient and
ordinary cohomology. The Iso is induced by native functor composition.

Source: derived here. -/
def nativeGrothendieckCoefficientModelCompNatIso (n : ℤ) :
    (RightDerivedFunctorPlusSingle.resPlus ⋙ (F ⋙ G).mapHomotopyCategoryPlus) ⋙
        (DerivedCategory.Plus.Qh ⋙ DerivedCategory.Plus.homologyFunctor A n) ≅
      (RightDerivedFunctorPlusSingle.resPlus ⋙ F.mapHomotopyCategoryPlus) ⋙
        ((G.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh) ⋙
          DerivedCategory.Plus.homologyFunctor A n) :=
  isoWhiskerRight
      (isoWhiskerLeft RightDerivedFunctorPlusSingle.resPlus
        (mapHomotopyCategoryPlusCompIso (Iso.refl (F ⋙ G))).symm) _ ≪≫
    associator _ _ _ ≪≫ isoWhiskerLeft _ (associator _ _ _) ≪≫
    (associator _ _ _).symm ≪≫ isoWhiskerLeft _ (associator _ _ _).symm

/-- **Iterated target model as a natural Iso.** Apply the second derived
functor to the first-resolution Iso, then read degree \(n\) cohomology.

Source: derived here. -/
def nativeGrothendieckIteratedTargetModelNatIso (n : ℤ) :
    DerivedCategory.Plus.singleFunctor C 0 ⋙ F.rightDerivedFunctorPlus ⋙
        G.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor A n ≅
      (RightDerivedFunctorPlusSingle.resPlus ⋙ F.mapHomotopyCategoryPlus) ⋙
        ((DerivedCategory.Plus.Qh ⋙ G.rightDerivedFunctorPlus) ⋙
          DerivedCategory.Plus.homologyFunctor A n) :=
  (associator _ _ _).symm ≪≫
    isoWhiskerRight (F.nativeFirstDerivedSingleResolutionIso) _ ≪≫
    associator _ _ _ ≪≫ isoWhiskerLeft _ (associator _ _ _) ≪≫
    (associator _ _ _).symm ≪≫ isoWhiskerLeft _ (associator _ _ _).symm

/-- **Natural ordinary-composition comparison.** This is the original
second unit, conjugated by the functorial models of its source and target.
No invertibility is needed to define the comparison.

Source: derived here. -/
def nativeGrothendieckOrdinaryCompositionNatTrans (n : ℕ) :
    (F ⋙ G).rightDerived n ⟶
      DerivedCategory.Plus.singleFunctor C 0 ⋙ F.rightDerivedFunctorPlus ⋙
        G.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor A (n : ℤ) :=
  (nativeGrothendieckOrdinaryCompositionModelNatIso F G n).hom ≫
    (nativeGrothendieckCoefficientModelCompNatIso F G (n : ℤ)).hom ≫
    whiskerLeft (RightDerivedFunctorPlusSingle.resPlus ⋙ F.mapHomotopyCategoryPlus)
      (whiskerRight G.rightDerivedFunctorPlusUnith
        (DerivedCategory.Plus.homologyFunctor A (n : ℤ))) ≫
    (nativeGrothendieckIteratedTargetModelNatIso F G (n : ℤ)).inv

/-- **The natural comparison has the original forward map.** Its
component is precisely the previously constructed map through \(I_X\).

Source: derived here. -/
@[simp]
theorem nativeGrothendieckOrdinaryCompositionNatTrans_app (X : C) (n : ℕ) :
    (nativeGrothendieckOrdinaryCompositionNatTrans F G n).app X =
      nativeGrothendieckOrdinaryCompositionComparison F G X n := by
  simp [nativeGrothendieckOrdinaryCompositionNatTrans,
    nativeGrothendieckOrdinaryCompositionModelNatIso,
    nativeGrothendieckCoefficientModelCompNatIso,
    nativeGrothendieckIteratedTargetModelNatIso,
    nativeGrothendieckOrdinaryCompositionComparison,
    nativeGrothendieckOrdinaryCompositionModelIso,
    nativeGrothendieckCoefficientModelCompIso,
    nativeGrothendieckSecondUnitModelMap,
    nativeGrothendieckIteratedTargetModelIso, Category.assoc]

/-- **Ordinary-composition source naturality.** A morphism \(f:X\to Y\)
commutes with the comparison into the original iterated derived target.

Source: derived here. -/
@[reassoc]
theorem nativeGrothendieckOrdinaryCompositionComparison_naturality
    {X Y : C} (f : X ⟶ Y) (n : ℕ) :
    ((F ⋙ G).rightDerived n).map f ≫
        nativeGrothendieckOrdinaryCompositionComparison F G Y n =
      nativeGrothendieckOrdinaryCompositionComparison F G X n ≫
        (DerivedCategory.Plus.homologyFunctor A (n : ℤ)).map
          (G.rightDerivedFunctorPlus.map
            (F.rightDerivedFunctorPlus.map ((DerivedCategory.Plus.singleFunctor C 0).map f))) := by
  simpa only [nativeGrothendieckOrdinaryCompositionNatTrans_app, Functor.comp_map] using
    (nativeGrothendieckOrdinaryCompositionNatTrans F G n).naturality f

variable [PreservesFiniteLimits G]

/-- **Invertible ordinary-composition comparison.** Source-injective
\(G\)-acyclicity makes the actual second unit, and hence the canonical
comparison from \(R^n(GF)(X)\), invertible.

Source: derived here. -/
theorem nativeGrothendieckOrdinaryCompositionComparison_isIso
    (hA : ∀ (J : C) [Injective J] (p : ℕ),
      IsZero ((G.rightDerived (p + 1)).obj (F.obj J))) (X : C) (n : ℕ) :
    IsIso (nativeGrothendieckOrdinaryCompositionComparison F G X n) := by
  letI := nativeGrothendieckSecondUnitModelMap_isIso F G hA X (n : ℤ)
  unfold nativeGrothendieckOrdinaryCompositionComparison
  infer_instance

/-- **Ordinary Grothendieck abutment Iso.** The forward map is the
canonical comparison through the same first resolution and second unit.

Source: derived here. -/
def nativeGrothendieckOrdinaryCompositionIso
    (hA : ∀ (J : C) [Injective J] (p : ℕ),
      IsZero ((G.rightDerived (p + 1)).obj (F.obj J))) (X : C) (n : ℕ) :
    ((F ⋙ G).rightDerived n).obj X ≅
      nativeGrothendieckFiveTermTarget F G X (n : ℤ) := by
  letI := nativeGrothendieckOrdinaryCompositionComparison_isIso F G hA X n
  exact asIso (nativeGrothendieckOrdinaryCompositionComparison F G X n)

/-- **Natural ordinary Grothendieck abutment Iso.** Invertibility is
proved on each component of the canonical comparison, not supplied.

Source: derived here. -/
def nativeGrothendieckOrdinaryCompositionNatIso
    (hA : ∀ (J : C) [Injective J] (p : ℕ),
      IsZero ((G.rightDerived (p + 1)).obj (F.obj J))) (n : ℕ) :
    (F ⋙ G).rightDerived n ≅
      DerivedCategory.Plus.singleFunctor C 0 ⋙ F.rightDerivedFunctorPlus ⋙
        G.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor A (n : ℤ) := by
  letI : ∀ X : C, IsIso ((nativeGrothendieckOrdinaryCompositionNatTrans F G n).app X) :=
    fun X => by
      rw [nativeGrothendieckOrdinaryCompositionNatTrans_app]
      exact nativeGrothendieckOrdinaryCompositionComparison_isIso F G hA X n
  letI := NatIso.isIso_of_isIso_app (nativeGrothendieckOrdinaryCompositionNatTrans F G n)
  exact asIso (nativeGrothendieckOrdinaryCompositionNatTrans F G n)

end CategoryTheory.Functor
