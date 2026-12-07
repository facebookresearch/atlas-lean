/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus

/-!
# Computing bounded-below right-derived functors on injective models

For a quasi-isomorphism `w : K → I` to a bounded-below complex of injective
objects, the derived unit gives `Q(F(I)) ≅ R⁺F(Q(K))`. Composing this comparison
with `R⁺F(Q(w))` recovers the unit on `I`; applying `F` to `w` and then the
comparison recovers the unit on `K`. These identities hold naturally and
induce the corresponding cohomology comparisons in every integer degree.

## References

* C. Weibel, *An Introduction to Homological Algebra* (1994), Chapter 10,
  "The Derived Category".
* The Stacks Project, "Derived Categories", revision
  `a04446e57ec1fbc252a871afcec7752fb2807b14`.
-/

@[expose] public section

noncomputable section

universe u₁ u₂ v₁ v₂ w₁ w₂

open CategoryTheory

namespace DerivedCategory.Plus

variable (C : Type u₁) [Category.{v₁} C] [Abelian C] [HasDerivedCategory.{w₁} C]

/-- For an abelian category `C` and an integer `n`, the degree-`n` cohomology
of a bounded-below cochain complex after localization is naturally isomorphic
to its degree-`n` cohomology before localization. -/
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

/-- For an injective model `w : K → I`, the comparison `Q(F(I)) ≅ R⁺F(Q(K))`
is the invertible unit on `I` followed by the inverse of `R⁺F(Q(w))`. -/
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

/-- Composing the model comparison with `R⁺F(Q(w))` recovers the unit on the injective model. -/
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

/-- Applying `F` to the augmentation and then the model comparison
recovers the derived unit on `K`. -/
@[reassoc]
theorem rightDerivedFunctorPlusModelIso_termwise_fac :
    DerivedCategory.Plus.Q.map (F.mapCochainComplexPlus.map R.w) ≫
        (F.rightDerivedFunctorPlusModelIso R).hom =
      F.rightDerivedFunctorPlusUnit.app K := by
  have : IsIso (DerivedCategory.Plus.Q.map R.w) :=
    Localization.inverts DerivedCategory.Plus.Q (CochainComplex.Plus.quasiIso C) R.w R.hw
  apply (cancel_mono
    (F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map R.w))).1
  rw [Category.assoc, F.rightDerivedFunctorPlusModelIso_hom_fac R]
  let w : K ⟶ ((InjectiveObject.ι C).mapCochainComplexPlus.obj R.X₁) := R.w
  have hn := F.rightDerivedFunctorPlusUnit.naturality w
  dsimp only [CochainComplex.Plus.localizerMorphism, Functor.comp_obj,
    Functor.comp_map] at hn ⊢
  exact hn

/-- Cohomology of `F(I)` is the cohomology of `R⁺F(Q(K))` in every integer degree. -/
def rightDerivedFunctorPlusModelHomologyIso (n : ℤ) :
    (F.mapCochainComplexPlus.obj
        ((InjectiveObject.ι C).mapCochainComplexPlus.obj R.X₁)).obj.homology n ≅
      (DerivedCategory.Plus.homologyFunctor D n).obj
        (F.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj K)) :=
  (DerivedCategory.Plus.homologyFunctorFactorsIso D n).symm.app
      (F.mapCochainComplexPlus.obj
        ((InjectiveObject.ι C).mapCochainComplexPlus.obj R.X₁)) ≪≫
    (DerivedCategory.Plus.homologyFunctor D n).mapIso (F.rightDerivedFunctorPlusModelIso R)

/-- The cohomology comparison intertwines `Hⁿ(F(w))` with the cohomology
of the derived unit on `K`. -/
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
