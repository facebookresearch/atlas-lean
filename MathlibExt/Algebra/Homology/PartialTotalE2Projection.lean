/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.PartialTotalProjectionCycles
public import MathlibExt.Algebra.Homology.PartialTotalPageTransitionNaturality
public import MathlibExt.Algebra.Homology.PartialTotalFiveTermStageTwo

/-!
# The actual horizontal projection in the native second-page coordinate

The original partial-total cycle class and the actual native page-one
cycle class agree after their native inclusions. The native homology
projection then gives the same page-two class as the original horizontal
chain projection.
-/

@[expose] public noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
  (B : HomologicalComplex₂ C (.down ℕ) (.down ℕ))

local notation "core" => CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat

namespace PartialTotalFirstPageChoice

variable (χ : PartialTotalFirstPageChoice B)

/-- The native cycle isomorphisms identify original row-homology cycles with the actual page-one HomologyData cycles. -/
def originalCyclesToNativeData (p q : ℕ) :
    (B.verticalHomologyComplex q).cycles p ≅ (χ.pageOneHomologyData p q).left.K :=
  let η := χ.pageTransitionIndex p q
  (HomologicalComplex.cyclesMapIso (B.partialTotalFirstPageVerticalHomologyIso q) p).symm ≪≫
    χ.restrictionCyclesIso (χ.restrictionIndex p q) ≪≫
    χ.pageOne.cyclesIsoSc' η.pqPrev (p, q) η.pqNext η.hpq η.hpq' ≪≫
      (χ.pageOneHomologyData p q).left.cyclesIso.symm

lemma originalCyclesToNativeData_i (p q : ℕ) :
    (χ.originalCyclesToNativeData p q).hom ≫ (χ.pageOneHomologyData p q).left.i =
      (B.verticalHomologyComplex q).iCycles p ≫
        (B.partialTotalFirstPageVerticalHomologyIso q).inv.f p ≫
          (χ.restrictionXIso (χ.restrictionIndex p q)).hom := by
  let η := χ.pageTransitionIndex p q
  simp only [originalCyclesToNativeData, Iso.trans_hom, Iso.symm_hom,
    HomologicalComplex.cyclesMapIso_inv, Category.assoc]
  rw [(χ.pageOneHomologyData p q).left.cyclesIso_inv_comp_iCycles,
    HomologicalComplex.cyclesIsoSc'_hom_iCycles_assoc,
    χ.restrictionCyclesIso_hom_iCycles,
    HomologicalComplex.cyclesMap_i_assoc]

private lemma firstPage_zero_coefficient (p : ℕ) :
    (χ.restrictionXIso (χ.restrictionIndex p 0)).inv ≫
        (B.partialTotalFirstPageVerticalHomologyIso 0).hom.f p =
      (B.partialTotalSpectralSequenceFirstPageRowIso p 0).hom ≫ (B.totalRowHomologyIso p 0).hom := by
  simp only [restrictionXIso, HomologicalComplex.restrictionXIso,
    partialTotalFirstPageVerticalHomologyIso, Iso.trans_hom, HomologicalComplex.comp_f,
    partialTotalFirstPageSignedVerticalHomologyIso_hom_f,
    partialTotalSignedVerticalHomologyIso_hom_f]
  simp only [ComplexShape.ε_zero, one_pow, one_smul, eqToIso_refl, Iso.refl_inv,
    Category.id_comp, Category.comp_id]

/-- The native HomologyData projection is the actual public second-page cycle projection. -/
@[reassoc]
lemma originalCyclesToNativeData_π (p q : ℕ) :
    (χ.originalCyclesToNativeData p q).hom ≫ (χ.pageOneHomologyData p q).left.π ≫
        (χ.pageTwoCoordinateIso p q).inv =
      (B.verticalHomologyComplex q).homologyπ p ≫
        (B.partialTotalSecondPageVerticalHomologyIso p q).inv := by
  let η := χ.pageTransitionIndex p q
  have h12 : B.partialTotalSpectralSequencePageOneTwoIso p q = χ.pageOneTwoIso p q := by rfl
  have hR : B.partialTotalFirstPageRowRestrictionHomologyIso p q =
      χ.restrictionHomologyIso (χ.restrictionIndex p q) := by rfl
  simp only [partialTotalSecondPageVerticalHomologyIso, Iso.trans_inv, Iso.symm_inv,
    HomologicalComplex.homologyMapIso_inv, h12, hR, Category.assoc]
  rw [HomologicalComplex.homologyπ_naturality_assoc,
    χ.homologyπ_restrictionHomologyIso_hom]
  simp only [pageOneTwoIso, pageOneHomologyCoordinateIso, Iso.trans_hom,
    Iso.symm_hom, Category.assoc]
  rw [HomologicalComplex.π_homologyIsoSc'_hom_assoc,
    (χ.pageOneHomologyData p q).left.homologyπ_comp_homologyIso_hom]
  simp only [originalCyclesToNativeData, Iso.trans_hom, Iso.symm_hom,
    HomologicalComplex.cyclesMapIso_inv, Category.assoc]

private lemma stage_cycles_agree (m : ℕ) :
    (B.partialTotal (m + 1)).homologyπ (m + 1) ≫
        (B.partialTotalStageCoreHomologyIso (m + 1) 0).inv ≫
          χ.stageToFirstPageCycles (m + 1) 0 =
      HomologicalComplex.cyclesMap (B.partialTotalι (m + 1) ≫ B.horizontalProjection) (m + 1) ≫
        (χ.originalCyclesToNativeData (m + 1) 0).hom := by
  let D := χ.pageOneHomologyData (m + 1) 0
  let r := χ.restrictionXIso (χ.restrictionIndex (m + 1) 0)
  let f := (B.partialTotalFirstPageVerticalHomologyIso 0).hom.f (m + 1)
  letI : Mono D.left.i := mono_of_isLimit_fork D.left.hi
  apply (cancel_mono (D.left.i ≫ r.inv ≫ f)).1
  simp only [Category.assoc]
  rw [χ.stageToFirstPageCycles_comp_i_assoc, χ.originalCyclesToNativeData_i_assoc]
  simp only [Iso.hom_inv_id_assoc]
  rw [χ.firstPage_zero_coefficient]
  rw [B.partialTotalStageToFirstPage_comp_rowIso]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Nat.add_zero]
  rw [B.partialTotal_projection_cycle_inclusion]

/-- Each positive horizontal stage class maps to its horizontal-projection class
in the native second-page coordinate. -/
@[reassoc]
lemma stageToSecondPage_comp_horizontalProjection (m : ℕ) :
    χ.stageToSecondPage (m + 1) 0 ≫
        (B.partialTotalSecondPageVerticalHomologyIso (m + 1) 0).hom =
      (B.partialTotalStageCoreHomologyIso (m + 1) 0).hom ≫
        HomologicalComplex.homologyMap (B.partialTotalι (m + 1) ≫ B.horizontalProjection) (m + 1) := by
  let K := B.partialTotal (m + 1)
  let e := B.partialTotalStageCoreHomologyIso (m + 1) 0
  apply (cancel_epi (K.homologyπ (m + 1) ≫ e.inv)).1
  simp only [stageToSecondPage, Category.assoc]
  rw [χ.stage_cycles_agree, χ.originalCyclesToNativeData_π]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact (HomologicalComplex.homologyπ_naturality
    (B.partialTotalι (m + 1) ≫ B.horizontalProjection) (m + 1)).symm

end PartialTotalFirstPageChoice

end HomologicalComplex₂
