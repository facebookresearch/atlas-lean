/-
Author: @toskua

The localization and derived-functor interfaces used here are from
Mathlib/Algebra/Homology/DerivedCategory/RightDerivedFunctorPlus.lean and
Mathlib/Algebra/Homology/DerivedCategory/Plus.lean.
Copyright (c) 2026 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus

/-!
# Computing bounded-below right-derived functors on injective models

A native right resolution is an actual quasi-isomorphism from a bounded-below
complex to a bounded-below complex of injective objects. The unit of the
right-derived functor is invertible on the latter complex. Together these
give the comparison between termwise application to the injective model and
the right-derived object, including the map from the original termwise image.
-/

@[expose] public section

noncomputable section

universe u₁ u₂ v₁ v₂ w₁ w₂

open CategoryTheory

namespace DerivedCategory.Plus

variable (C : Type u₁) [Category.{v₁} C] [Abelian C] [HasDerivedCategory.{w₁} C]

/-- Homology after the bounded-below localization is the literal cochain homology functor. -/
def homologyFunctorFactorsIso (n : ℤ) :
    Q ⋙ homologyFunctor C n ≅
      CochainComplex.Plus.ι C ⋙
        HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) n :=
  (Functor.associator Q ι (DerivedCategory.homologyFunctor C n)).symm ≪≫
    Functor.isoWhiskerRight (QCompιIso C) (DerivedCategory.homologyFunctor C n) ≪≫
    Functor.associator (CochainComplex.Plus.ι C) DerivedCategory.Q
      (DerivedCategory.homologyFunctor C n) ≪≫
    Functor.isoWhiskerLeft (CochainComplex.Plus.ι C) (DerivedCategory.homologyFunctorFactors C n)

end DerivedCategory.Plus

namespace CategoryTheory.Functor

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [HasDerivedCategory.{w₁} C]
  [EnoughInjectives C]
  {D : Type u₂} [Category.{v₂} D] [Abelian D] [HasDerivedCategory.{w₂} D]
  (F : C ⥤ D) [F.Additive]

variable {K : CochainComplex.Plus C}
  (R : (CochainComplex.Plus.localizerMorphism C).RightResolution K)

/-- An injective model computes the actual bounded-below right-derived object. -/
def rightDerivedFunctorPlusModelIso :
    DerivedCategory.Plus.Q.obj
        (F.mapCochainComplexPlus.obj
          ((InjectiveObject.ι C).mapCochainComplexPlus.obj R.X₁)) ≅
      F.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj K) :=
  asIso (F.rightDerivedFunctorPlusUnit.app
      ((InjectiveObject.ι C).mapCochainComplexPlus.obj R.X₁)) ≪≫
    (F.rightDerivedFunctorPlus.mapIso
      (Localization.isoOfHom DerivedCategory.Plus.Q
        (CochainComplex.Plus.quasiIso C) R.w R.hw)).symm

/-- The model comparison followed by the derived augmentation is the native unit on the model. -/
@[reassoc]
theorem rightDerivedFunctorPlusModelIso_hom_fac :
    (F.rightDerivedFunctorPlusModelIso R).hom ≫
        F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map R.w) =
      F.rightDerivedFunctorPlusUnit.app
        ((InjectiveObject.ι C).mapCochainComplexPlus.obj R.X₁) := by
  let e := Localization.isoOfHom DerivedCategory.Plus.Q
    (CochainComplex.Plus.quasiIso C) R.w R.hw
  simp only [rightDerivedFunctorPlusModelIso, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_inv, asIso_hom]
  rw [Category.assoc]
  have he : e.hom = DerivedCategory.Plus.Q.map R.w := rfl
  rw [← he, ← F.rightDerivedFunctorPlus.map_comp, e.inv_hom_id,
    F.rightDerivedFunctorPlus.map_id]
  dsimp only [CochainComplex.Plus.localizerMorphism, Functor.comp_obj]
  exact Category.comp_id (F.rightDerivedFunctorPlusUnit.app
    ((InjectiveObject.ι C).mapCochainComplexPlus.obj R.X₁))

/-- Applying the functor to the actual augmentation gives the canonical map from termwise
application to right derivation. -/
@[reassoc]
theorem rightDerivedFunctorPlusModelIso_termwise_fac :
    DerivedCategory.Plus.Q.map (F.mapCochainComplexPlus.map R.w) ≫
        (F.rightDerivedFunctorPlusModelIso R).hom =
      F.rightDerivedFunctorPlusUnit.app K := by
  letI : IsIso (DerivedCategory.Plus.Q.map R.w) :=
    Localization.inverts DerivedCategory.Plus.Q (CochainComplex.Plus.quasiIso C) R.w R.hw
  apply (cancel_mono
    (F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map R.w))).1
  rw [Category.assoc, F.rightDerivedFunctorPlusModelIso_hom_fac R]
  let w : K ⟶ ((InjectiveObject.ι C).mapCochainComplexPlus.obj R.X₁) := R.w
  have hn := F.rightDerivedFunctorPlusUnit.naturality w
  dsimp only [CochainComplex.Plus.localizerMorphism, Functor.comp_obj,
    Functor.comp_map] at hn ⊢
  exact hn

/-- The literal cohomology of the termwise image of an injective model computes cohomology
of the bounded-below right-derived object in every integer degree. -/
def rightDerivedFunctorPlusModelHomologyIso (n : ℤ) :
    (F.mapCochainComplexPlus.obj
        ((InjectiveObject.ι C).mapCochainComplexPlus.obj R.X₁)).obj.homology n ≅
      (DerivedCategory.Plus.homologyFunctor D n).obj
        (F.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj K)) :=
  (DerivedCategory.Plus.homologyFunctorFactorsIso D n).symm.app
      (F.mapCochainComplexPlus.obj
        ((InjectiveObject.ι C).mapCochainComplexPlus.obj R.X₁)) ≪≫
    (DerivedCategory.Plus.homologyFunctor D n).mapIso (F.rightDerivedFunctorPlusModelIso R)

/-- The cohomological model comparison retains the actual map from termwise application. -/
@[reassoc]
theorem rightDerivedFunctorPlusModelHomologyIso_termwise_fac (n : ℤ) :
    HomologicalComplex.homologyMap (F.mapCochainComplexPlus.map R.w).hom n ≫
        (F.rightDerivedFunctorPlusModelHomologyIso R n).hom =
      (DerivedCategory.Plus.homologyFunctorFactorsIso D n).inv.app
          (F.mapCochainComplexPlus.obj K) ≫
        (DerivedCategory.Plus.homologyFunctor D n).map
          (F.rightDerivedFunctorPlusUnit.app K) := by
  let e := DerivedCategory.Plus.homologyFunctorFactorsIso D n
  let H := DerivedCategory.Plus.homologyFunctor D n
  let I := (InjectiveObject.ι C).mapCochainComplexPlus.obj R.X₁
  let w : K ⟶ I := R.w
  simp only [rightDerivedFunctorPlusModelHomologyIso, Iso.trans_hom, Iso.app_hom,
    Iso.symm_hom, Functor.mapIso_hom]
  have he := e.inv.naturality (F.mapCochainComplexPlus.map w)
  change HomologicalComplex.homologyMap (F.mapCochainComplexPlus.map w).hom n ≫
      e.inv.app (F.mapCochainComplexPlus.obj I) =
    e.inv.app (F.mapCochainComplexPlus.obj K) ≫
      H.map (DerivedCategory.Plus.Q.map (F.mapCochainComplexPlus.map w)) at he
  dsimp only [CochainComplex.Plus.localizerMorphism] at he ⊢
  rw [← Category.assoc, he, Category.assoc, ← H.map_comp,
    F.rightDerivedFunctorPlusModelIso_termwise_fac R]

end CategoryTheory.Functor
