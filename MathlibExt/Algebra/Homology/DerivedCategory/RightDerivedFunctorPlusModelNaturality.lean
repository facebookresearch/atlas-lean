/-
Author: @toskua

The native right-derived transformation interface used here is from
Mathlib/Algebra/Homology/DerivedCategory/RightDerivedFunctorPlus.lean.
Copyright (c) 2026 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusModelComparison

/-!
# Naturality of bounded-below derived-model comparisons

The comparison is natural for actual maps of injective models lying over a
cochain map. A natural transformation of coefficient functors gives the
corresponding square through the native right-derived transformation.
-/

@[expose] public section

noncomputable section

universe u₁ u₂ v₁ v₂ w₁ w₂

open CategoryTheory

namespace CategoryTheory.Functor

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [HasDerivedCategory.{w₁} C]
  [EnoughInjectives C]
  {D : Type u₂} [Category.{v₂} D] [Abelian D] [HasDerivedCategory.{w₂} D]
  (F : C ⥤ D) [F.Additive]

/-- A commuting square of actual augmentations gives the naturality square of derived
model comparisons. -/
@[reassoc]
theorem rightDerivedFunctorPlusModelIso_naturality
    {K L : CochainComplex.Plus C}
    (R : (CochainComplex.Plus.localizerMorphism C).RightResolution K)
    (S : (CochainComplex.Plus.localizerMorphism C).RightResolution L)
    (f : K ⟶ L) (g : R.X₁ ⟶ S.X₁)
    (h : R.w ≫ (InjectiveObject.ι C).mapCochainComplexPlus.map g = f ≫ S.w) :
    DerivedCategory.Plus.Q.map
        (F.mapCochainComplexPlus.map ((InjectiveObject.ι C).mapCochainComplexPlus.map g)) ≫
        (F.rightDerivedFunctorPlusModelIso S).hom =
      (F.rightDerivedFunctorPlusModelIso R).hom ≫
        F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map f) := by
  letI : IsIso (DerivedCategory.Plus.Q.map S.w) :=
    Localization.inverts DerivedCategory.Plus.Q (CochainComplex.Plus.quasiIso C) S.w S.hw
  apply (cancel_mono (F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map S.w))).1
  have hd := congrArg
    (fun k ↦ F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map k)) h
  simp only [Functor.map_comp] at hd
  simp only [Category.assoc, F.rightDerivedFunctorPlusModelIso_hom_fac S]
  rw [← hd, ← Category.assoc, F.rightDerivedFunctorPlusModelIso_hom_fac R]
  simpa only [Functor.comp_map] using F.rightDerivedFunctorPlusUnit.naturality
    ((InjectiveObject.ι C).mapCochainComplexPlus.map g)

end CategoryTheory.Functor

namespace CategoryTheory.NatTrans

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [HasDerivedCategory.{w₁} C]
  [EnoughInjectives C]
  {D : Type u₂} [Category.{v₂} D] [Abelian D] [HasDerivedCategory.{w₂} D]
  {F G : C ⥤ D} [F.Additive] [G.Additive]

/-- Coefficient transformations commute with the actual injective-model comparison. -/
@[reassoc]
theorem rightDerivedFunctorPlusModelIso_naturality (τ : F ⟶ G)
    {K : CochainComplex.Plus C}
    (R : (CochainComplex.Plus.localizerMorphism C).RightResolution K) :
    (F.rightDerivedFunctorPlusModelIso R).hom ≫
        τ.rightDerivedFunctorPlus.app (DerivedCategory.Plus.Q.obj K) =
      DerivedCategory.Plus.Q.map (τ.mapCochainComplexPlus.app
          ((InjectiveObject.ι C).mapCochainComplexPlus.obj R.X₁)) ≫
        (G.rightDerivedFunctorPlusModelIso R).hom := by
  letI : IsIso (DerivedCategory.Plus.Q.map R.w) :=
    Localization.inverts DerivedCategory.Plus.Q (CochainComplex.Plus.quasiIso C) R.w R.hw
  apply (cancel_mono (G.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map R.w))).1
  have hτ := τ.rightDerivedFunctorPlus.naturality (DerivedCategory.Plus.Q.map R.w)
  simp only [Category.assoc, G.rightDerivedFunctorPlusModelIso_hom_fac]
  rw [← hτ]
  rw [← Category.assoc, F.rightDerivedFunctorPlusModelIso_hom_fac]
  exact τ.rightDerivedFunctorPlus_fac_app
    ((InjectiveObject.ι C).mapCochainComplexPlus.obj R.X₁)

end CategoryTheory.NatTrans
