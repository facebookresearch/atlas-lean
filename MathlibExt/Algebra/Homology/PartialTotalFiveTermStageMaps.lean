/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.PartialTotalStageToSecondPage
public import MathlibExt.Algebra.Homology.PartialTotalFiveTerm
public import MathlibExt.Algebra.Homology.SpectralObject.StageQuotientPadding

/-!
# The actual stage maps of the native five-term sequence

The native page-two stage map is the original interval quotient into its
finite `E` window. Endpoint padding and the actual image-cokernel
comparison identify the degree-one map with the stable-image quotient
edge. The degree-two map uses the actual next-page kernel inclusion.
-/

@[expose] public noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
  (B : HomologicalComplex₂ C (.down ℕ) (.down ℕ))

local notation "X" => B.partialTotalSpectralObject
local notation "core" => CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat

namespace PartialTotalFirstPageChoice

variable (χ : PartialTotalFirstPageChoice B)

unseal CategoryTheory.Abelian.SpectralObject.spectralSequence in
/-- The original native cycle quotient maps the stage class directly into the actual finite page-two window. -/
@[reassoc]
lemma stageToSecondPage_raw (p q : ℕ) :
    let η := χ.pageTransitionIndex p q
    χ.stageToSecondPage p q ≫ (χ.pageTwoCoordinateIso p q).hom =
      (X.H η.n₁).map (twoδ₁Toδ₀
        (homOfLE (bot_le : (⊥ : EInt) ≤ η.i₀'))
        (homOfLE (η.hi₀'₁.trans η.hi₁₂))
        (homOfLE (bot_le : (⊥ : EInt) ≤ η.i₂)) (by subsingleton)) ≫
      (X.cokernelSequenceE (homOfLE η.hi₀'₁) (homOfLE η.hi₁₂) (homOfLE η.hi₂₃')
        (homOfLE (η.hi₀'₁.trans η.hi₁₂)) (by subsingleton)
          η.n₀ η.n₁ η.n₂ η.hn₁ η.hn₂).g := by
  let η := χ.pageTransitionIndex p q
  rw [χ.stageToSecondPage_comp_coordinate, χ.pageOneHomologyData_left_π]
  dsimp only [stageToFirstPageCycles]
  have h := X.cokernelSequenceE_g_naturality
    (homOfLE η.hi₀'₁) (homOfLE η.hi₁₂) (homOfLE η.hi₂₃)
    (homOfLE (η.hi₀'₁.trans η.hi₁₂)) (by subsingleton)
    (homOfLE η.hi₀'₁) (homOfLE η.hi₁₂) (homOfLE η.hi₂₃')
    (homOfLE (η.hi₀'₁.trans η.hi₁₂)) (by subsingleton)
    (fourδ₄Toδ₃' η.i₀' η.i₁ η.i₂ η.i₃ η.i₃'
      η.hi₀'₁ η.hi₁₂ η.hi₂₃ η.hi₃₃')
    (𝟙 (mk₁ (homOfLE (η.hi₀'₁.trans η.hi₁₂))))
    (by subsingleton) (by subsingleton) η.n₀ η.n₁ η.n₂ η.hn₁ η.hn₂
  rw [reassoc_of% h, Functor.map_id, Category.id_comp]

/-- In total degree one the actual page-two quotient is the original stable-image quotient in the same native
coordinates. -/
@[reassoc]
lemma stageToSecondPage_one_comp_stableIso :
    χ.stageToSecondPage 1 0 ≫
        (B.partialTotalStablePageImageCokernelIso 2 (by decide) 1 0 (by decide) (by decide)).hom =
      X.stableIntervalStepToImage (-1) (1 : EInt) ≫
        cokernel.π (X.stableIntervalImageMap (-1) (show (0 : EInt) ≤ 1 by decide)) := by
  let hL := B.isZero_partialTotalSpectralObjectHObj_bot_to_neg 0 (-1) (by decide)
  let hR := B.isZero_partialTotalSpectralObjectHObj_toTop_of_le 2 2 (le_refl 2)
  let P := X.finiteIntervalPaddingIso (-1)
    (show (-1 : EInt) ≤ 0 by decide) (show (0 : EInt) ≤ 1 by decide)
    (show (1 : EInt) ≤ 2 by decide) hL hR
  let Q := X.stableIntervalImageCokernelIso (-1) (show (0 : EInt) ≤ 1 by decide)
  have hpage :
      (B.partialTotalStablePageImageCokernelIso 2 (by decide) 1 0 (by decide) (by decide)).hom =
        (χ.pageTwoCoordinateIso 1 0).hom ≫ P.hom ≫ Q.hom := by
    rfl
  rw [hpage]
  rw [reassoc_of% (χ.stageToSecondPage_raw 1 0)]
  have hpad := X.stage_quotient_finiteIntervalPaddingIso (-1)
    (show (-1 : EInt) ≤ 0 by decide) (show (0 : EInt) ≤ 1 by decide)
    (show (1 : EInt) ≤ 2 by decide) hL hR
  rw [reassoc_of% hpad]
  rw [← X.stableIntervalStepToImage_comp_imageToStable_assoc (-1)
    (show (0 : EInt) ≤ 1 by decide), X.stableIntervalImageToStable_comp_iso_hom]

/-- The degree-one five-term edge sends the original stage class to the native page-two quotient. -/
@[reassoc]
lemma stableIntervalStep_comp_FiveTermLast :
    X.stableIntervalStepToAbutment (-1) (1 : EInt) ≫ B.partialTotalFiveTermLast =
      χ.stageToSecondPage 1 0 := by
  let e := B.partialTotalStablePageImageCokernelIso 2 (by decide) 1 0 (by decide) (by decide)
  apply (cancel_mono e.hom).1
  rw [χ.stageToSecondPage_one_comp_stableIso]
  have hfac : X.stableIntervalStepToImage (-1) (1 : EInt) ≫
      image.ι (X.stableIntervalStepToAbutment (-1) (1 : EInt)) =
        X.stableIntervalStepToAbutment (-1) (1 : EInt) :=
    image.fac (X.stableIntervalStepToAbutment (-1) (1 : EInt))
  rw [← hfac, Category.assoc, B.partialTotalImageInclusion_comp_FiveTermLast_assoc]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

end PartialTotalFirstPageChoice

end HomologicalComplex₂
