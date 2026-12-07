/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.PartialTotalNativeD2Kernel

/-!
# The degree-two stage class in the same five-term sequence

The actual stable-image quotient gives the native page-three stage map.
The native d2-kernel inclusion sends this map to the native page-two
stage quotient. The equality uses the original lower and upper window
maps of the same spectral object.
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

/-- The actual degree-two stage class maps to the native page-three finite quotient. -/
def partialTotalStageToD2PageThree : X.stableIntervalStep (-2) (2 : EInt) ⟶ (S.page 3).X (2, 0) :=
  (X.H (-2)).map (twoδ₁Toδ₀
      (homOfLE (bot_le : (⊥ : EInt) ≤ -1)) (homOfLE (show (-1 : EInt) ≤ 2 by decide))
      (homOfLE (bot_le : (⊥ : EInt) ≤ 2)) (by subsingleton)) ≫
    (X.cokernelSequenceE (homOfLE (show (-1 : EInt) ≤ 1 by decide))
      (homOfLE (show (1 : EInt) ≤ 2 by decide)) (homOfLE (show (2 : EInt) ≤ 4 by decide))
      (homOfLE (show (-1 : EInt) ≤ 2 by decide)) (by subsingleton)
        (-3) (-2) (-1) (by decide) (by decide)).g ≫
      (B.partialTotalD2PageThreeRawIso).inv

/-- Native padding identifies the original page-three stage quotient with the actual stable-image quotient. -/
@[reassoc]
lemma partialTotalStageToD2PageThree_comp_stableIso :
    B.partialTotalStageToD2PageThree ≫
        (B.partialTotalStablePageImageCokernelIso 3 (by decide) 2 0 (by decide) (by decide)).hom =
      X.stableIntervalStepToImage (-2) (2 : EInt) ≫
        cokernel.π (X.stableIntervalImageMap (-2) (show (1 : EInt) ≤ 2 by decide)) := by
  let hL := B.isZero_partialTotalSpectralObjectHObj_bot_to_neg (-1) (-1) (by decide)
  let hR := B.isZero_partialTotalSpectralObjectHObj_toTop_of_le 4 3 (by decide)
  let P := X.finiteIntervalPaddingIso (-2) (show (-1 : EInt) ≤ 1 by decide)
    (show (1 : EInt) ≤ 2 by decide) (show (2 : EInt) ≤ 4 by decide) hL hR
  let Q := X.stableIntervalImageCokernelIso (-2) (show (1 : EInt) ≤ 2 by decide)
  have hpage :
      (B.partialTotalStablePageImageCokernelIso 3 (by decide) 2 0 (by decide) (by decide)).hom =
        (B.partialTotalD2PageThreeRawIso).hom ≫ P.hom ≫ Q.hom := by rfl
  rw [hpage]
  simp only [partialTotalStageToD2PageThree, Category.assoc, Iso.inv_hom_id_assoc]
  have hpad := X.stage_quotient_finiteIntervalPaddingIso (-2)
    (show (-1 : EInt) ≤ 1 by decide) (show (1 : EInt) ≤ 2 by decide)
    (show (2 : EInt) ≤ 4 by decide) hL hR
  rw [reassoc_of% hpad]
  rw [← X.stableIntervalStepToImage_comp_imageToStable_assoc (-2)
    (show (1 : EInt) ≤ 2 by decide), X.stableIntervalImageToStable_comp_iso_hom]

/-- The actual degree-two stable-image projection maps the original stage class to this same native page-three
quotient. -/
@[reassoc]
lemma stableIntervalStep_comp_H2LastColumnProjection :
    X.stableIntervalStepToAbutment (-2) (2 : EInt) ≫ B.partialTotalH2LastColumnProjection =
      B.partialTotalStageToD2PageThree := by
  let e := B.partialTotalStablePageImageCokernelIso 3 (by decide) 2 0 (by decide) (by decide)
  apply (cancel_mono e.hom).1
  rw [B.partialTotalStageToD2PageThree_comp_stableIso]
  have hfac : X.stableIntervalStepToImage (-2) (2 : EInt) ≫
      image.ι (X.stableIntervalStepToAbutment (-2) (2 : EInt)) =
        X.stableIntervalStepToAbutment (-2) (2 : EInt) :=
    image.fac (X.stableIntervalStepToAbutment (-2) (2 : EInt))
  rw [← hfac, Category.assoc, B.partialTotalImageInclusion_comp_H2LastColumnProjection_assoc]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

namespace PartialTotalFirstPageChoice

variable (χ : PartialTotalFirstPageChoice B)

/-- The actual 2-to-3 kernel inclusion sends the original page-three stage class to the original native
page-two quotient. -/
@[reassoc]
lemma stageToD2PageThree_comp_kernel :
    B.partialTotalStageToD2PageThree ≫
        CategoryTheory.SpectralSequence.firstQuadrantD2KernelInclusion S =
      χ.stageToSecondPage 2 0 := by
  let D := B.partialTotalD2NativeHomologyData
  let e₂ := B.partialTotalD2PageTwoRawIso
  let g₃ := (X.cokernelSequenceE (homOfLE (show (-1 : EInt) ≤ 1 by decide))
    (homOfLE (show (1 : EInt) ≤ 2 by decide)) (homOfLE (show (2 : EInt) ≤ 3 by decide))
    (homOfLE (show (-1 : EInt) ≤ 2 by decide)) (by subsingleton)
      (-3) (-2) (-1) (by decide) (by decide)).g
  let g₄ := (X.cokernelSequenceE (homOfLE (show (-1 : EInt) ≤ 1 by decide))
    (homOfLE (show (1 : EInt) ≤ 2 by decide)) (homOfLE (show (2 : EInt) ≤ 4 by decide))
    (homOfLE (show (-1 : EInt) ≤ 2 by decide)) (by subsingleton)
      (-3) (-2) (-1) (by decide) (by decide)).g
  have hu : g₃ ≫ D.left.π = g₄ := by
    rw [B.partialTotalD2Native_left_π]
    have h := X.cokernelSequenceE_g_naturality
      (homOfLE (show (-1 : EInt) ≤ 1 by decide)) (homOfLE (show (1 : EInt) ≤ 2 by decide))
      (homOfLE (show (2 : EInt) ≤ 3 by decide)) (homOfLE (show (-1 : EInt) ≤ 2 by decide))
      (by subsingleton)
      (homOfLE (show (-1 : EInt) ≤ 1 by decide)) (homOfLE (show (1 : EInt) ≤ 2 by decide))
      (homOfLE (show (2 : EInt) ≤ 4 by decide)) (homOfLE (show (-1 : EInt) ≤ 2 by decide))
      (by subsingleton)
      (fourδ₄Toδ₃' (-1 : EInt) 1 2 3 4 (by decide) (by decide) (by decide) (by decide))
      (𝟙 (mk₁ (homOfLE (show (-1 : EInt) ≤ 2 by decide))))
      (by subsingleton) (by subsingleton) (-3) (-2) (-1) (by decide) (by decide)
    simpa only [Functor.map_id, Category.id_comp] using h
  have hu' : g₄ ≫ (asIso D.left.π).inv = g₃ := by
    rw [← hu]
    simp only [asIso_inv, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  have hl := X.cokernelSequenceE_g_naturality
    (homOfLE (show (-1 : EInt) ≤ 1 by decide)) (homOfLE (show (1 : EInt) ≤ 2 by decide))
    (homOfLE (show (2 : EInt) ≤ 3 by decide)) (homOfLE (show (-1 : EInt) ≤ 2 by decide))
    (by subsingleton)
    (homOfLE (show (0 : EInt) ≤ 1 by decide)) (homOfLE (show (1 : EInt) ≤ 2 by decide))
    (homOfLE (show (2 : EInt) ≤ 3 by decide)) (homOfLE (show (0 : EInt) ≤ 2 by decide))
    (by subsingleton)
    (fourδ₁Toδ₀' (-1 : EInt) 0 1 2 3 (by decide) (by decide) (by decide) (by decide))
    (twoδ₁Toδ₀ (homOfLE (show (-1 : EInt) ≤ 0 by decide))
      (homOfLE (show (0 : EInt) ≤ 2 by decide)) (homOfLE (show (-1 : EInt) ≤ 2 by decide))
      (by subsingleton)) (by subsingleton) (by subsingleton)
    (-3) (-2) (-1) (by decide) (by decide)
  have he₂ : e₂ = χ.pageTwoCoordinateIso 2 0 := by rfl
  apply (cancel_mono e₂.hom).1
  rw [B.partialTotalD2KernelInclusion_native]
  simp only [partialTotalStageToD2PageThree, Category.assoc, Iso.inv_hom_id_assoc]
  rw [hu', B.partialTotalD2Native_left_i]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [reassoc_of% hl, ← Functor.map_comp, he₂, χ.stageToSecondPage_raw]
  congr 1
  ext i
  fin_cases i <;> subsingleton

/-- The degree-two five-term edge sends the original stage class to the native page-two quotient. -/
@[reassoc]
lemma stableIntervalStep_comp_FiveTermFirst :
    X.stableIntervalStepToAbutment (-2) (2 : EInt) ≫ B.partialTotalFiveTermFirst =
      χ.stageToSecondPage 2 0 := by
  simp only [partialTotalFiveTermFirst, Category.assoc]
  rw [B.stableIntervalStep_comp_H2LastColumnProjection_assoc, χ.stageToD2PageThree_comp_kernel]

end PartialTotalFirstPageChoice

end HomologicalComplex₂
