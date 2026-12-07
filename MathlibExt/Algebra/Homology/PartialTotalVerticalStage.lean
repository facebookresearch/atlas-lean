/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.PartialTotalZeroStageRow
public import MathlibExt.Algebra.Homology.PartialTotalFiveTermStageMaps

/-!
# The original zero stage in the vertical five-term edge

The actual native transition at the target of the second-page
differential identifies its next-page cokernel projection. The
original zero-stage class maps through that projection to its image
in total degree one. This identifies the vertical edge of the same
five-term sequence with the original zero-column stage map.
-/

@[expose] public noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
  (B : HomologicalComplex₂ C (.down ℕ) (.down ℕ))

local notation "X" => B.partialTotalSpectralObject
local notation "core" => CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat
local notation "S" => X.spectralSequence core
local notation "c₂" => ComplexShape.spectralSequenceNat (-2, 1)

unseal CategoryTheory.Abelian.SpectralObject.spectralSequence in
/-- The actual native homology data at the target of the same second-page differential. -/
def partialTotalD2TargetHomologyData :
    ((S.page 2).sc' (c₂.prev (0, 1)) (0, 1) (c₂.next (0, 1))).HomologyData :=
  X.spectralSequenceHomologyData core 2 3 (by decide) (by decide)
    (c₂.prev (0, 1)) (0, 1) (c₂.next (0, 1)) rfl rfl
    (-3 : EInt) (-2 : EInt) (-1 : EInt) (0 : EInt) (1 : EInt) (2 : EInt)
    rfl rfl rfl rfl rfl rfl (-2) (-1) 0 rfl (by decide) (by decide)

def partialTotalD2TargetPageTwoRawIso :
    (S.page 2).X (0, 1) ≅
      X.E (homOfLE (show (-2 : EInt) ≤ -1 by decide))
        (homOfLE (show (-1 : EInt) ≤ 0 by decide))
        (homOfLE (show (0 : EInt) ≤ 1 by decide)) (-2) (-1) 0 (by decide) (by decide) :=
  X.spectralSequencePageXIso core 2 (by decide) (0, 1) (-2) (-1) 0 1
    rfl rfl rfl rfl (-2) (-1) 0 rfl (by decide) (by decide)

def partialTotalD2TargetPageThreeRawIso :
    (S.page 3).X (0, 1) ≅
      X.E (homOfLE (show (-3 : EInt) ≤ -1 by decide))
        (homOfLE (show (-1 : EInt) ≤ 0 by decide))
        (homOfLE (show (0 : EInt) ≤ 2 by decide)) (-2) (-1) 0 (by decide) (by decide) :=
  X.spectralSequencePageXIso core 3 (by decide) (0, 1) (-3) (-1) 0 2
    rfl rfl rfl rfl (-2) (-1) 0 rfl (by decide) (by decide)

unseal CategoryTheory.Abelian.SpectralObject.spectralSequence in
lemma partialTotalD2Target_left_i :
    (B.partialTotalD2TargetHomologyData).left.i =
      X.mapFourδ₁Toδ₀' (-3 : EInt) (-2) (-1) 0 1
        (by decide) (by decide) (by decide) (by decide) (-2) (-1) 0
        (by decide) (by decide) ≫ (B.partialTotalD2TargetPageTwoRawIso).inv := rfl

unseal CategoryTheory.Abelian.SpectralObject.spectralSequence in
lemma partialTotalD2Target_left_π :
    (B.partialTotalD2TargetHomologyData).left.π =
      X.mapFourδ₄Toδ₃' (-3 : EInt) (-1) 0 1 2
        (by decide) (by decide) (by decide) (by decide) (-2) (-1) 0
        (by decide) (by decide) := rfl

private lemma target_successor_iso :
    (S.iso 2 3 (0, 1)).hom =
      (B.partialTotalD2TargetHomologyData).left.homologyIso.hom ≫
        (B.partialTotalD2TargetPageThreeRawIso).inv := by
  have h := X.spectralSequence_iso core 2 3 (by decide) (by decide)
    (c₂.prev (0, 1)) (0, 1) (c₂.next (0, 1)) rfl rfl
    (-3 : EInt) (-2) (-1) 0 1 2 rfl rfl rfl rfl rfl rfl
    (-2) (-1) 0 rfl (by decide) (by decide)
  simpa only [Iso.trans_hom, HomologicalComplex.homologyIsoSc'_eq_refl,
    Iso.refl_hom, Category.id_comp] using congrArg Iso.hom h

/-- The native next-page cokernel projection uses the actual homology data of this same differential. -/
@[reassoc]
lemma partialTotalD2Target_i_comp_cokernelProjection :
    (B.partialTotalD2TargetHomologyData).left.i ≫
        CategoryTheory.SpectralSequence.firstQuadrantD2CokernelProjection S =
      (B.partialTotalD2TargetHomologyData).left.π ≫
        (B.partialTotalD2TargetPageThreeRawIso).inv := by
  let D := B.partialTotalD2TargetHomologyData
  let P := CategoryTheory.SpectralSequence.firstQuadrantD2TargetHomologyIso S
  have hi : D.left.i = D.left.cyclesIso.inv ≫ (S.page 2).iCycles (0, 1) :=
    (D.left.cyclesIso_inv_comp_iCycles).symm
  have hπ : D.left.π =
      D.left.cyclesIso.inv ≫ (S.page 2).homologyπ (0, 1) ≫ D.left.homologyIso.hom := by
    apply (cancel_mono D.left.homologyIso.inv).1
    rw [D.left.π_comp_homologyIso_inv]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [hi, CategoryTheory.SpectralSequence.firstQuadrantD2CokernelProjection_eq,
    hπ, B.target_successor_iso]
  simp only [Category.assoc]
  rw [← HomologicalComplex.homology_π_ι_assoc]
  change D.left.cyclesIso.inv ≫ (S.page 2).homologyπ (0, 1) ≫
      P.hom ≫ P.inv ≫ (D.left.homologyIso.hom ≫
        (B.partialTotalD2TargetPageThreeRawIso).inv) = _
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

/-- The actual zero-stage class in the native cycle object of the two-to-three transition. -/
def zeroStageToD2Cycles :
    X.stableIntervalStep (-1) (0 : EInt) ⟶ (B.partialTotalD2TargetHomologyData).left.K :=
  (X.H (-1)).map (twoδ₁Toδ₀
    (homOfLE (bot_le : (⊥ : EInt) ≤ -3)) (homOfLE (show (-3 : EInt) ≤ 0 by decide))
    (homOfLE (bot_le : (⊥ : EInt) ≤ 0)) (by subsingleton)) ≫
      (X.cokernelSequenceE (homOfLE (show (-3 : EInt) ≤ -1 by decide))
        (homOfLE (show (-1 : EInt) ≤ 0 by decide)) (homOfLE (show (0 : EInt) ≤ 1 by decide))
        (homOfLE (show (-3 : EInt) ≤ 0 by decide)) (by subsingleton)
        (-2) (-1) 0 (by decide) (by decide)).g

/-- The actual zero-stage class in the native page-three finite quotient. -/
def zeroStageToD2PageThree :
    X.stableIntervalStep (-1) (0 : EInt) ⟶ (S.page 3).X (0, 1) :=
  (X.H (-1)).map (twoδ₁Toδ₀
    (homOfLE (bot_le : (⊥ : EInt) ≤ -3)) (homOfLE (show (-3 : EInt) ≤ 0 by decide))
    (homOfLE (bot_le : (⊥ : EInt) ≤ 0)) (by subsingleton)) ≫
      (X.cokernelSequenceE (homOfLE (show (-3 : EInt) ≤ -1 by decide))
        (homOfLE (show (-1 : EInt) ≤ 0 by decide)) (homOfLE (show (0 : EInt) ≤ 2 by decide))
        (homOfLE (show (-3 : EInt) ≤ 0 by decide)) (by subsingleton)
        (-2) (-1) 0 (by decide) (by decide)).g ≫
          (B.partialTotalD2TargetPageThreeRawIso).inv

@[reassoc]
lemma zeroStageToD2Cycles_comp_π :
    B.zeroStageToD2Cycles ≫ (B.partialTotalD2TargetHomologyData).left.π ≫
        (B.partialTotalD2TargetPageThreeRawIso).inv =
      B.zeroStageToD2PageThree := by
  rw [B.partialTotalD2Target_left_π]
  have h := X.cokernelSequenceE_g_naturality
    (homOfLE (show (-3 : EInt) ≤ -1 by decide)) (homOfLE (show (-1 : EInt) ≤ 0 by decide))
    (homOfLE (show (0 : EInt) ≤ 1 by decide)) (homOfLE (show (-3 : EInt) ≤ 0 by decide))
    (by subsingleton)
    (homOfLE (show (-3 : EInt) ≤ -1 by decide)) (homOfLE (show (-1 : EInt) ≤ 0 by decide))
    (homOfLE (show (0 : EInt) ≤ 2 by decide)) (homOfLE (show (-3 : EInt) ≤ 0 by decide))
    (by subsingleton)
    (fourδ₄Toδ₃' (-3 : EInt) (-1) 0 1 2 (by decide) (by decide) (by decide) (by decide))
    (𝟙 (mk₁ (homOfLE (show (-3 : EInt) ≤ 0 by decide))))
    (by subsingleton) (by subsingleton) (-2) (-1) 0 (by decide) (by decide)
  simp only [Functor.map_id, Category.id_comp] at h
  simp only [zeroStageToD2Cycles, zeroStageToD2PageThree, Category.assoc]
  rw [reassoc_of% h]

/-- Native padding identifies the same zero-stage class with its stable image quotient. -/
@[reassoc]
lemma zeroStageToD2PageThree_comp_stableIso :
    B.zeroStageToD2PageThree ≫
        (B.partialTotalStablePageImageCokernelIso 3 (by decide) 0 1 (by decide) (by decide)).hom =
      X.stableIntervalStepToImage (-1) (0 : EInt) ≫
        cokernel.π (X.stableIntervalImageMap (-1) (show (-1 : EInt) ≤ 0 by decide)) := by
  let hL := B.isZero_partialTotalSpectralObjectHObj_bot_to_neg 0 (-3) (by decide)
  let hR := B.isZero_partialTotalSpectralObjectHObj_toTop_of_le 2 2 (le_refl 2)
  let P := X.finiteIntervalPaddingIso (-1) (show (-3 : EInt) ≤ -1 by decide)
    (show (-1 : EInt) ≤ 0 by decide) (show (0 : EInt) ≤ 2 by decide) hL hR
  let Q := X.stableIntervalImageCokernelIso (-1) (show (-1 : EInt) ≤ 0 by decide)
  have hpage :
      (B.partialTotalStablePageImageCokernelIso 3 (by decide) 0 1 (by decide) (by decide)).hom =
        (B.partialTotalD2TargetPageThreeRawIso).hom ≫ P.hom ≫ Q.hom := by rfl
  rw [hpage]
  simp only [zeroStageToD2PageThree, Category.assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% (X.stage_quotient_finiteIntervalPaddingIso (-1)
    (show (-3 : EInt) ≤ -1 by decide) (show (-1 : EInt) ≤ 0 by decide)
    (show (0 : EInt) ≤ 2 by decide) hL hR)]
  rw [← X.stableIntervalStepToImage_comp_imageToStable_assoc (-1)
    (show (-1 : EInt) ≤ 0 by decide), X.stableIntervalImageToStable_comp_iso_hom]

@[reassoc]
lemma zeroStageToD2PageThree_comp_firstColumn :
    B.zeroStageToD2PageThree ≫ B.partialTotalH1FirstColumnIso.hom ≫
        image.ι (X.stableIntervalStepToAbutment (-1) (0 : EInt)) =
      X.stableIntervalStepToAbutment (-1) (0 : EInt) := by
  let e := B.partialTotalStablePageImageCokernelIso 3 (by decide) 0 1 (by decide) (by decide)
  have h :
      X.stableIntervalStepToImage (-1) (0 : EInt) ≫ B.partialTotalH1FirstColumnIso.inv =
        B.zeroStageToD2PageThree := by
    apply (cancel_mono e.hom).1
    rw [B.partialTotalH1FirstColumnIso_inv]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact (B.zeroStageToD2PageThree_comp_stableIso).symm
  rw [← h]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  exact image.fac (X.stableIntervalStepToAbutment (-1) (0 : EInt))

namespace PartialTotalFirstPageChoice

variable (χ : PartialTotalFirstPageChoice B)

@[reassoc]
lemma zeroStageToD2Cycles_comp_i :
    B.zeroStageToD2Cycles ≫ (B.partialTotalD2TargetHomologyData).left.i =
      χ.stageToSecondPage 0 1 := by
  let e₂ := B.partialTotalD2TargetPageTwoRawIso
  have hl := X.cokernelSequenceE_g_naturality
    (homOfLE (show (-3 : EInt) ≤ -1 by decide)) (homOfLE (show (-1 : EInt) ≤ 0 by decide))
    (homOfLE (show (0 : EInt) ≤ 1 by decide)) (homOfLE (show (-3 : EInt) ≤ 0 by decide))
    (by subsingleton)
    (homOfLE (show (-2 : EInt) ≤ -1 by decide)) (homOfLE (show (-1 : EInt) ≤ 0 by decide))
    (homOfLE (show (0 : EInt) ≤ 1 by decide)) (homOfLE (show (-2 : EInt) ≤ 0 by decide))
    (by subsingleton)
    (fourδ₁Toδ₀' (-3 : EInt) (-2) (-1) 0 1 (by decide) (by decide) (by decide) (by decide))
    (twoδ₁Toδ₀ (homOfLE (show (-3 : EInt) ≤ -2 by decide))
      (homOfLE (show (-2 : EInt) ≤ 0 by decide)) (homOfLE (show (-3 : EInt) ≤ 0 by decide))
      (by subsingleton)) (by subsingleton) (by subsingleton)
      (-2) (-1) 0 (by decide) (by decide)
  have he₂ : e₂ = χ.pageTwoCoordinateIso 0 1 := by rfl
  apply (cancel_mono e₂.hom).1
  rw [B.partialTotalD2Target_left_i]
  simp only [zeroStageToD2Cycles, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [reassoc_of% hl, ← Functor.map_comp, he₂, χ.stageToSecondPage_raw]
  congr 1
  ext i
  fin_cases i <;> subsingleton

/-- The actual zero-stage class maps through the same native second-page differential cokernel. -/
@[reassoc]
lemma stageToSecondPage_zero_one_comp_cokernelProjection :
    χ.stageToSecondPage 0 1 ≫
        CategoryTheory.SpectralSequence.firstQuadrantD2CokernelProjection S =
      B.zeroStageToD2PageThree := by
  rw [← χ.zeroStageToD2Cycles_comp_i, Category.assoc,
    B.partialTotalD2Target_i_comp_cokernelProjection,
    B.zeroStageToD2Cycles_comp_π]

/-- The vertical five-term edge of this same spectral sequence sends the original zero-stage class to its
original total cohomology class. -/
@[reassoc]
lemma stageToSecondPage_zero_one_comp_FiveTermThird :
    χ.stageToSecondPage 0 1 ≫ B.partialTotalFiveTermThird =
      X.stableIntervalStepToAbutment (-1) (0 : EInt) := by
  rw [B.partialTotalFiveTermThird_eq]
  simp only [Category.assoc]
  rw [χ.stageToSecondPage_zero_one_comp_cokernelProjection_assoc,
    B.zeroStageToD2PageThree_comp_firstColumn]

end PartialTotalFirstPageChoice

end HomologicalComplex₂
