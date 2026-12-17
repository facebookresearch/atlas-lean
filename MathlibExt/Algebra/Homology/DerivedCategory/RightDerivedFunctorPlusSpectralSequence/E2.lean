/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Released under Apache 2.0 license.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusSpectralSequence
public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusSingle
public import MathlibExt.Algebra.Homology.SpectralObjectPageMapNaturality
public import MathlibExt.Algebra.Homology.GenericSpectralSequenceMapCompatibility

/-!
# The second page of the canonical bounded-below right-derived spectral sequence

The actual page-two objects identify with `R^p F(H^q K)`. The identification
uses the canonical length-one truncation comparison, the native shift
comparison, and the ordinary right-derived singleton calculation. Naturality
uses the existing native-page map of spectral objects, including its first
page presentation law; no independently chosen page is substituted.
-/

@[expose] public noncomputable section

namespace CategoryTheory.Functor

open ComposableArrows
open CategoryTheory.Abelian.SpectralObject
open SpectralSequenceDataCore

universe u₁ u₂ v₁ v₂ w₁ w₂

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [Abelian C] [Abelian D] [HasDerivedCategory.{w₁} C] [HasDerivedCategory.{w₂} D]
  [EnoughInjectives C] (F : C ⥤ D) [F.Additive]

/-- The same native spectral sequence is functorial, including the actual
successor-page homology isomorphisms. -/
def rightDerivedFunctorPlusSpectralSequenceFunctor :
    DerivedCategory.Plus C ⥤ CategoryTheory.SpectralSequence D
      (fun r ↦ ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)) 2 := by
  letI : ∀ S : Abelian.SpectralObject D EInt, S.HasSpectralSequence coreE₂Cohomological := by
    intro S
    infer_instance
  exact F.rightDerivedFunctorPlusSpectralObjectFunctor ⋙
    spectralObjectSpectralSequenceFunctor coreE₂Cohomological

/-- The actual native spectral-sequence map induced by the original
derived morphism, with no separately supplied page maps. -/
def rightDerivedFunctorPlusSpectralSequenceMap
    {K L : DerivedCategory.Plus C} (f : K ⟶ L) :
    F.rightDerivedFunctorPlusSpectralSequence K ⟶ F.rightDerivedFunctorPlusSpectralSequence L :=
  (F.rightDerivedFunctorPlusSpectralObjectFunctor.map f).spectralSequenceMap
    coreE₂Cohomological

/-- The actual native fixed-page map induced by a map of bounded-below
derived objects. -/
def rightDerivedFunctorPlusSpectralSequencePageMap
    {K L : DerivedCategory.Plus C} (f : K ⟶ L) (r : ℤ) (hr : 2 ≤ r) :
    (F.rightDerivedFunctorPlusSpectralSequence K).page r hr ⟶
      (F.rightDerivedFunctorPlusSpectralSequence L).page r hr :=
  (F.rightDerivedFunctorPlusSpectralObjectFunctor.map f).spectralSequencePageMap
    coreE₂Cohomological r hr

/-- The full spectral-sequence map uses exactly the fixed-page maps
already used for the E₂ calculation. -/
@[simp]
theorem rightDerivedFunctorPlusSpectralSequenceMap_hom
    {K L : DerivedCategory.Plus C} (f : K ⟶ L) (r : ℤ) (hr : 2 ≤ r) :
    (F.rightDerivedFunctorPlusSpectralSequenceMap f).hom r hr =
      F.rightDerivedFunctorPlusSpectralSequencePageMap f r hr := rfl

unseal CategoryTheory.Abelian.SpectralObject.spectralSequence in
/-- The interval calculation of the second page is natural for the actual
fixed-page map. -/
theorem rightDerivedFunctorPlusSpectralSequenceE2IntervalIso_naturality
    {K L : DerivedCategory.Plus C} (f : K ⟶ L) (p q : ℤ) :
    (F.rightDerivedFunctorPlusSpectralSequencePageMap f 2 le_rfl).f (p, q) ≫
      (F.rightDerivedFunctorPlusSpectralSequenceE2IntervalIso L p q).hom =
    (F.rightDerivedFunctorPlusSpectralSequenceE2IntervalIso K p q).hom ≫
      (DerivedCategory.Plus.homologyFunctor D (p + q)).map
        (F.rightDerivedFunctorPlus.map
          ((DerivedCategory.Plus.TStructure.t.truncGELT q (q + 1)).map f)) := by
  simpa only [rightDerivedFunctorPlusSpectralSequencePageMap,
    rightDerivedFunctorPlusSpectralSequence, rightDerivedFunctorPlusSpectralObject,
    CategoryTheory.Abelian.SpectralObject.spectralSequence,
    CategoryTheory.Abelian.SpectralObject.SpectralSequence.page,
    rightDerivedFunctorPlusSpectralSequenceE2IntervalIso,
    Hom.spectralSequencePageMap, Hom.pageMap,
    rightDerivedFunctorPlusSpectralObject_H_obj,
    rightDerivedFunctorPlusSpectralObject_H_map,
    Triangulated.TStructure.eTruncGE_obj_coe, Triangulated.TStructure.eTruncLT_obj_coe,
    Functor.comp_obj, Functor.comp_map] using
    Hom.pageMapComponent_spectralSequenceFirstPageXIso_hom
      (F.rightDerivedFunctorPlusSpectralObjectFunctor.map f) coreE₂Cohomological
      (p, q) (q : EInt) ((q + 1 : ℤ) : EInt)
      (coreE₂Cohomological_i₁ (p, q)).symm
      (coreE₂Cohomological_i₂ (p, q)).symm
      (p + q - 1) (p + q) (p + q + 1)
      (coreE₂Cohomological_deg (p, q)).symm (by omega) rfl

/-- The natural functor calculation from the length-one truncation to the
ordinary right-derived functor of its cohomology object. -/
def rightDerivedFunctorPlusSpectralSequenceIntervalDerivedIso (p : ℕ) (q : ℤ) :
    DerivedCategory.Plus.TStructure.t.truncGELT q (q + 1) ⋙
      F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D (p + q : ℤ) ≅
    DerivedCategory.Plus.homologyFunctor C q ⋙ F.rightDerived p :=
  isoWhiskerRight
    (DerivedCategory.Plus.truncGELTIsoHomologyFunctorCompSingleFunctor q)
    (F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D (p + q : ℤ)) ≪≫
  associator _ _ _ ≪≫
  isoWhiskerLeft (DerivedCategory.Plus.homologyFunctor C q)
    (DerivedCategory.Plus.singleFunctorCompHomologyFunctorShiftIso
      F.rightDerivedFunctorPlus p q) ≪≫
  isoWhiskerLeft (DerivedCategory.Plus.homologyFunctor C q)
    (F.rightDerivedFunctorPlusSingleIso p)

/-- The actual second-page object is `R^p F(H^q K)`. -/
def rightDerivedFunctorPlusSpectralSequenceE2Iso
    (K : DerivedCategory.Plus C) (p : ℕ) (q : ℤ) :
    ((F.rightDerivedFunctorPlusSpectralSequence K).page 2).X (p, q) ≅
      (F.rightDerived p).obj ((DerivedCategory.Plus.homologyFunctor C q).obj K) :=
  F.rightDerivedFunctorPlusSpectralSequenceE2IntervalIso K p q ≪≫
    (F.rightDerivedFunctorPlusSpectralSequenceIntervalDerivedIso p q).app K

/-- Naturality of the second-page identification in the original derived
input, for the same sequence's actual page map. -/
@[reassoc]
theorem rightDerivedFunctorPlusSpectralSequenceE2Iso_naturality
    {K L : DerivedCategory.Plus C} (f : K ⟶ L) (p : ℕ) (q : ℤ) :
    (F.rightDerivedFunctorPlusSpectralSequencePageMap f 2 le_rfl).f (p, q) ≫
      (F.rightDerivedFunctorPlusSpectralSequenceE2Iso L p q).hom =
    (F.rightDerivedFunctorPlusSpectralSequenceE2Iso K p q).hom ≫
      (F.rightDerived p).map ((DerivedCategory.Plus.homologyFunctor C q).map f) := by
  have hnat :
      (DerivedCategory.Plus.homologyFunctor D (p + q : ℤ)).map
          (F.rightDerivedFunctorPlus.map
            ((DerivedCategory.Plus.TStructure.t.truncGELT q (q + 1)).map f)) ≫
        ((F.rightDerivedFunctorPlusSpectralSequenceIntervalDerivedIso p q).app L).hom =
      ((F.rightDerivedFunctorPlusSpectralSequenceIntervalDerivedIso p q).app K).hom ≫
        (F.rightDerived p).map ((DerivedCategory.Plus.homologyFunctor C q).map f) := by
    simpa only [Functor.comp_obj, Functor.comp_map, Iso.app_hom] using
      (F.rightDerivedFunctorPlusSpectralSequenceIntervalDerivedIso p q).hom.naturality f
  dsimp only [rightDerivedFunctorPlusSpectralSequenceE2Iso, Iso.trans_hom]
  rw [← Category.assoc,
    F.rightDerivedFunctorPlusSpectralSequenceE2IntervalIso_naturality f p q,
    Category.assoc, hnat, ← Category.assoc]

end CategoryTheory.Functor
