/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusGradedPageCone
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.Tactic.NormNum

/-!
# Bounded page projections on a rational singleton

The rational module in degree three gives a bounded input whose actual
page-two class and graded abutment are nonzero. Its independently formed
coefficient-one class is recovered by the actual inverse-page projection.
The same projection sends the actual derived doubling map to coefficient two.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite

namespace MathlibExtTest.RightDerivedFunctorPlusBoundedPages

private abbrev RationalModules := ModuleCat.{0} ℚ

local instance : HasDerivedCategory.{1} RationalModules :=
  HasDerivedCategory.standard RationalModules

private abbrev M : RationalModules := ModuleCat.of ℚ ℚ

private abbrev F : RationalModules ⥤ RationalModules := 𝟭 _

private abbrev K : DerivedCategory.Plus RationalModules :=
  (DerivedCategory.Plus.singleFunctor RationalModules 3).obj M

private abbrev pageObject : RationalModules :=
  ((F.rightDerivedFunctorPlusSpectralSequence K).page 2).X (0, 3)

private abbrev gradedObject : RationalModules :=
  F.rightDerivedFunctorPlusGraded K 3 0

private def pageCoordinate : pageObject ≅ M :=
  F.rightDerivedFunctorPlusSpectralSequenceE2Iso K 0 3 ≪≫
    F.rightDerivedZeroIsoSelf.app
      ((DerivedCategory.Plus.homologyFunctor RationalModules 3).obj K) ≪≫
    (DerivedCategory.Plus.singleFunctorCompHomologyFunctorIso
      (C := RationalModules) 3).app M

private def stableCoordinate : pageObject ≅ gradedObject :=
  F.rightDerivedFunctorPlusPageGradedIso K 3 2 le_rfl 0 3 (by decide) (by decide)

private def rawClass : M ⟶ gradedObject :=
  (pageCoordinate.symm ≪≫ stableCoordinate).hom

private abbrev projection : gradedObject ⟶ pageObject :=
  F.rightDerivedFunctorPlusGradedToPage K 3 0 3 0

private lemma projection_eq : projection = stableCoordinate.inv := by
  have h := F.rightDerivedFunctorPlusGradedToPage_eq_stableTransition K 3 0 3 0
    (Nat.zero_le _)
  simpa [projection, stableCoordinate,
    CategoryTheory.Functor.rightDerivedFunctorPlusPageTowerStart,
    CategoryTheory.Functor.rightDerivedFunctorPlusPageTowerStableOffset] using h

private lemma rawClass_projection : rawClass ≫ projection = pageCoordinate.inv := by
  rw [projection_eq]
  simp only [rawClass, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

example : K.IsGE 3 := by infer_instance

example :
    CategoryTheory.Functor.rightDerivedFunctorPlusPageTowerStableOffset 0 0 3 = 3 := by
  norm_num [CategoryTheory.Functor.rightDerivedFunctorPlusPageTowerStableOffset,
    CategoryTheory.Functor.rightDerivedFunctorPlusPageTowerStart]

example :
    (rawClass ≫ projection ≫ pageCoordinate.hom).hom (1 : ℚ) = 1 := by
  rw [← Category.assoc, rawClass_projection, Iso.inv_hom_id]
  rfl

example : rawClass ≫ projection ≠ 0 := by
  intro h
  have h' := congrArg (fun f : M ⟶ pageObject => f ≫ pageCoordinate.hom) h
  rw [rawClass_projection, Iso.inv_hom_id, zero_comp] at h'
  have hv := congrArg (fun f : M ⟶ M => f.hom (1 : ℚ)) h'
  change (1 : ℚ) = 0 at hv
  exact one_ne_zero hv

private abbrev doubleCoefficient : M ⟶ M := (2 : ℕ) • 𝟙 M

private abbrev doubling : K ⟶ K :=
  (DerivedCategory.Plus.singleFunctor RationalModules 3).map doubleCoefficient

private abbrev pageDoubling : pageObject ⟶ pageObject :=
  ((F.rightDerivedFunctorPlusSpectralSequenceMap doubling).hom 2 le_rfl).f (0, 3)

private lemma pageCoordinate_doubling :
    pageDoubling ≫ pageCoordinate.hom = pageCoordinate.hom ≫ doubleCoefficient := by
  let e₂ := F.rightDerivedFunctorPlusSpectralSequenceE2Iso K 0 3
  let e₀ := F.rightDerivedZeroIsoSelf.app
    ((DerivedCategory.Plus.homologyFunctor RationalModules 3).obj K)
  let eH := (DerivedCategory.Plus.singleFunctorCompHomologyFunctorIso
    (C := RationalModules) 3).app M
  let h := (DerivedCategory.Plus.homologyFunctor RationalModules 3).map doubling
  have h₂ : pageDoubling ≫ e₂.hom = e₂.hom ≫ (F.rightDerived 0).map h := by
    simpa only [pageDoubling,
      CategoryTheory.Functor.rightDerivedFunctorPlusSpectralSequenceMap_hom] using
      F.rightDerivedFunctorPlusSpectralSequenceE2Iso_naturality doubling 0 3
  have h₀ : (F.rightDerived 0).map h ≫ e₀.hom = e₀.hom ≫ h :=
    F.rightDerivedZeroIsoSelf.hom.naturality h
  have hH : h ≫ eH.hom = eH.hom ≫ doubleCoefficient :=
    (DerivedCategory.Plus.singleFunctorCompHomologyFunctorIso
      (C := RationalModules) 3).hom.naturality doubleCoefficient
  change pageDoubling ≫ (e₂.hom ≫ e₀.hom ≫ eH.hom) =
    (e₂.hom ≫ e₀.hom ≫ eH.hom) ≫ doubleCoefficient
  calc
    pageDoubling ≫ (e₂.hom ≫ e₀.hom ≫ eH.hom) =
        (pageDoubling ≫ e₂.hom) ≫ e₀.hom ≫ eH.hom := by
      simp only [Category.assoc]
    _ = (e₂.hom ≫ (F.rightDerived 0).map h) ≫ e₀.hom ≫ eH.hom := by rw [h₂]
    _ = e₂.hom ≫ ((F.rightDerived 0).map h ≫ e₀.hom) ≫ eH.hom := by
      simp only [Category.assoc]
    _ = e₂.hom ≫ (e₀.hom ≫ h) ≫ eH.hom := by rw [h₀]
    _ = e₂.hom ≫ e₀.hom ≫ (h ≫ eH.hom) := by simp only [Category.assoc]
    _ = e₂.hom ≫ e₀.hom ≫ (eH.hom ≫ doubleCoefficient) := by rw [hH]
    _ = (e₂.hom ≫ e₀.hom ≫ eH.hom) ≫ doubleCoefficient := by
      simp only [Category.assoc]

private lemma gradedDoubling_projection :
    F.rightDerivedFunctorPlusGradedMap doubling 3 0 ≫ projection =
      projection ≫ pageDoubling := by
  simpa [projection, pageDoubling,
    CategoryTheory.Functor.rightDerivedFunctorPlusPageTowerStart] using
    F.rightDerivedFunctorPlusGradedToPage_naturality doubling 3 0 3 0

example :
    (rawClass ≫ F.rightDerivedFunctorPlusGradedMap doubling 3 0 ≫
      projection ≫ pageCoordinate.hom).hom (1 : ℚ) = 2 := by
  have hc : rawClass ≫ F.rightDerivedFunctorPlusGradedMap doubling 3 0 ≫
      projection ≫ pageCoordinate.hom = doubleCoefficient := by
    calc
      rawClass ≫ F.rightDerivedFunctorPlusGradedMap doubling 3 0 ≫
          projection ≫ pageCoordinate.hom =
          rawClass ≫ projection ≫ pageDoubling ≫ pageCoordinate.hom := by
        rw [reassoc_of% gradedDoubling_projection]
      _ = pageCoordinate.inv ≫ pageDoubling ≫ pageCoordinate.hom := by
        rw [reassoc_of% rawClass_projection]
      _ = pageCoordinate.inv ≫ pageCoordinate.hom ≫ doubleCoefficient := by
        rw [pageCoordinate_doubling]
      _ = doubleCoefficient := by rw [Iso.inv_hom_id_assoc]
  rw [hc]
  norm_num [doubleCoefficient]

end MathlibExtTest.RightDerivedFunctorPlusBoundedPages
