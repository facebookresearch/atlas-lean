/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.PartialTotalE2Projection
public import MathlibExt.Algebra.Homology.PartialTotalEndpointNaturality

/-!
# The actual horizontal projection gives both native horizontal edges

The original stage-to-abutment map is epic in total degrees one and two.
On that stage the native five-term edge agrees with the actual page-two
cycle quotient. Its ordinary second-page coordinate is the homology map
of the original horizontal chain projection.
-/

@[expose] public noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
  (B : HomologicalComplex₂ C (.down ℕ) (.down ℕ))

local notation "X" => B.partialTotalSpectralObject
local notation "core" => CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat

/-- The actual degree-one horizontal edge is the homology map of the original horizontal chain projection. -/
lemma partialTotalFiveTermLast_eq_horizontalProjection :
    B.partialTotalFiveTermLast =
      (B.partialTotalSpectralAbutmentHomologyIso 1).hom ≫
        HomologicalComplex.homologyMap B.horizontalProjection 1 ≫
          (B.partialTotalSecondPageVerticalHomologyIso 1 0).inv := by
  let χ := B.partialTotalFirstPageChoice
  let s := X.stableIntervalStepToAbutment (-1) (1 : EInt)
  letI : IsIso (image.ι s) := B.partialTotalStageImageInclusion_isIso 1 1 (le_refl 1)
  letI : Epi s := by rw [← image.fac s]; infer_instance
  apply (cancel_epi s).1
  apply (cancel_mono (B.partialTotalSecondPageVerticalHomologyIso 1 0).hom).1
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [χ.stableIntervalStep_comp_FiveTermLast_assoc,
    χ.stageToSecondPage_comp_horizontalProjection]
  have hStage : B.partialTotalStageCoreHomologyIso 1 0 = B.partialTotalSpectralStepHomologyIso 1 1 := by
    rfl
  rw [hStage, B.partialTotalSpectralStepToAbutment_comp_iso_hom_assoc]
  simp only [HomologicalComplex.homologyMap_comp, Category.assoc]

/-- The actual degree-two horizontal edge, including its native d2-kernel factor,
is the homology map of the same original horizontal chain projection. -/
lemma partialTotalFiveTermFirst_eq_horizontalProjection :
    B.partialTotalFiveTermFirst =
      (B.partialTotalSpectralAbutmentHomologyIso 2).hom ≫
        HomologicalComplex.homologyMap B.horizontalProjection 2 ≫
          (B.partialTotalSecondPageVerticalHomologyIso 2 0).inv := by
  let χ := B.partialTotalFirstPageChoice
  let s := X.stableIntervalStepToAbutment (-2) (2 : EInt)
  letI : IsIso (image.ι s) := B.partialTotalStageImageInclusion_isIso 2 2 (le_refl 2)
  letI : Epi s := by rw [← image.fac s]; infer_instance
  apply (cancel_epi s).1
  apply (cancel_mono (B.partialTotalSecondPageVerticalHomologyIso 2 0).hom).1
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [χ.stableIntervalStep_comp_FiveTermFirst_assoc,
    χ.stageToSecondPage_comp_horizontalProjection]
  have hStage : B.partialTotalStageCoreHomologyIso 2 0 = B.partialTotalSpectralStepHomologyIso 2 2 := by
    rfl
  rw [hStage, B.partialTotalSpectralStepToAbutment_comp_iso_hom_assoc]
  simp only [HomologicalComplex.homologyMap_comp, Category.assoc]

end HomologicalComplex₂
