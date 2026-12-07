/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.PartialTotalVerticalStage

/-!
# The vertical edge and the actual zero-column inclusion

The native second-page zero-column quotient followed by the vertical
five-term edge is the original zero-column map to total homology. The
calibration uses the same stage map and the same second-page
differential cokernel.
-/

@[expose] public noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
  (B : HomologicalComplex₂ C (.down ℕ) (.down ℕ))

/-- The vertical edge of the same spectral sequence has the actual zero-column total-homology coordinate. -/
@[reassoc]
lemma zeroColumnProjection_comp_FiveTermThird :
    zeroHomologyProjection (B.verticalHomologyComplex 1) ≫
        (B.partialTotalSecondPageVerticalHomologyIso 0 1).inv ≫
          B.partialTotalFiveTermThird ≫ (B.partialTotalSpectralAbutmentHomologyIso 1).hom =
      HomologicalComplex.homologyMap B.zeroColumnInclusion 1 := by
  let χ := B.partialTotalFirstPageChoice
  let e := B.zeroStageRowHomologyIso 1
  have h :
      e.hom ≫ zeroHomologyProjection (B.verticalHomologyComplex 1) ≫
          (B.partialTotalSecondPageVerticalHomologyIso 0 1).inv =
        χ.stageToSecondPage 0 1 := by
    rw [← χ.stageToSecondPage_comp_zeroColumn 1]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  apply (cancel_epi e.hom).1
  simp only [Category.assoc]
  rw [reassoc_of% h, χ.stageToSecondPage_zero_one_comp_FiveTermThird_assoc,
    B.zeroStageRowHomologyIso_comp_zeroColumnInclusion]

end HomologicalComplex₂
