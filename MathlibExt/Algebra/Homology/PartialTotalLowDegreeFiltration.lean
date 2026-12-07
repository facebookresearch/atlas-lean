/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.PartialTotalEndpointVanishing
public import MathlibExt.Algebra.Homology.SpectralSequence.FirstQuadrantD2KernelCokernel

/-!
# The low-degree filtration of a first-quadrant total
Graph: new
Place: CategoryTheory/homological-algebra/complexes-and-homology

The page-three object `(0,1)` is the image of the first column in total
degree one. The stable page-two object `(1,0)` is the quotient of total
degree one by that image. In total degree two, the quotient by the first
two columns surjects onto the page-three object `(2,0)`.

All comparisons use endpoint stabilization of the same partial-total
spectral object and the images of its stage-to-total maps.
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

/-- The image at a stage which contains the total degree is the full abutment. -/
lemma partialTotalStageImageInclusion_isIso (n p : ℕ) (h : n ≤ p) :
    IsIso (image.ι (X.stableIntervalStepToAbutment (-(n : ℤ)) ((p : ℤ) : EInt))) := by
  let s := X.stableIntervalStepToAbutment (-(n : ℤ)) ((p : ℤ) : EInt)
  let a := B.partialTotalSpectralStepHomologyIso n p
  let b := B.partialTotalSpectralAbutmentHomologyIso n
  have hs : s = a.hom ≫ HomologicalComplex.homologyMap (B.partialTotalι p) n ≫ b.inv := by
    apply (cancel_mono b.hom).1
    rw [B.partialTotalSpectralStepToAbutment_comp_iso_hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  letI : Epi (HomologicalComplex.homologyMap (B.partialTotalι p) n) :=
    B.epi_homologyMap_partialTotalι_of_le p n h
  letI : Epi s := by rw [hs]; infer_instance
  letI : Epi (image.ι s) := epi_of_epi_fac (image.fac s)
  exact isIso_of_mono_of_epi _

private lemma negativeImage_isZero (n : ℤ) :
    IsZero (image (X.stableIntervalStepToAbutment n (-1 : EInt))) := by
  have h : IsZero (X.stableIntervalStep n (-1 : EInt)) :=
    B.isZero_partialTotalSpectralObjectHObj_bot_to_neg n (-1) (by decide)
  exact IsZero.of_epi (factorThruImage (X.stableIntervalStepToAbutment n (-1 : EInt))) h

/-- The page-three first-column object is its image in total degree one. -/
def partialTotalH1FirstColumnIso :
    (S.page 3).X (0, 1) ≅ image (X.stableIntervalStepToAbutment (-1) (0 : EInt)) := by
  let φ := X.stableIntervalImageMap (-1) (show (-1 : EInt) ≤ 0 by decide)
  letI : Mono (cokernel.π φ) :=
    (ShortComplex.exact_cokernel φ).mono_g ((negativeImage_isZero B (-1)).eq_of_src _ _)
  letI : IsIso (cokernel.π φ) := isIso_of_mono_of_epi _
  exact B.partialTotalStablePageImageCokernelIso 3 (by decide) 0 1 (by decide) (by decide) ≪≫
    (asIso (cokernel.π φ)).symm

/-- The inverse first-column coordinate is the stable image-quotient projection. -/
lemma partialTotalH1FirstColumnIso_inv :
    (B.partialTotalH1FirstColumnIso).inv =
      cokernel.π (X.stableIntervalImageMap (-1) (show (-1 : EInt) ≤ 0 by decide)) ≫
        (B.partialTotalStablePageImageCokernelIso 3 (by decide) 0 1
          (by decide) (by decide)).inv := rfl

/-- The stable horizontal degree-one object is the quotient by the first-column image. -/
def partialTotalH1QuotientIso :
    (S.page 2).X (1, 0) ≅
      cokernel (image.ι (X.stableIntervalStepToAbutment (-1) (0 : EInt))) := by
  let s₀ := X.stableIntervalStepToAbutment (-1) (0 : EInt)
  let s₁ := X.stableIntervalStepToAbutment (-1) (1 : EInt)
  let φ := X.stableIntervalImageMap (-1) (show (0 : EInt) ≤ 1 by decide)
  letI : IsIso (image.ι s₁) := partialTotalStageImageInclusion_isIso B 1 1 (le_refl 1)
  let e := asIso (image.ι s₁)
  have hφ : φ ≫ e.hom = (Iso.refl (image s₀)).hom ≫ image.ι s₀ := by
    rw [Category.id_comp]
    exact X.stableIntervalImageMap_comp_ι (-1) (show (0 : EInt) ≤ 1 by decide)
  exact B.partialTotalStablePageImageCokernelIso 2 (by decide) 1 0 (by decide) (by decide) ≪≫
    cokernel.mapIso φ (image.ι s₀) (Iso.refl _) e hφ

/-- The last degree-two filtration quotient maps onto the page-three source of `d₂`. -/
def partialTotalH2LastColumnProjection :
    X.stableIntervalAbutment (-2) ⟶ (S.page 3).X (2, 0) := by
  let s₂ := X.stableIntervalStepToAbutment (-2) (2 : EInt)
  let φ := X.stableIntervalImageMap (-2) (show (1 : EInt) ≤ 2 by decide)
  letI : IsIso (image.ι s₂) := partialTotalStageImageInclusion_isIso B 2 2 (le_refl 2)
  exact (asIso (image.ι s₂)).inv ≫ cokernel.π φ ≫
    (B.partialTotalStablePageImageCokernelIso 3 (by decide) 2 0 (by decide) (by decide)).inv

/-- On the full last-stage image, the degree-two edge is the stable quotient projection. -/
@[reassoc]
lemma partialTotalImageInclusion_comp_H2LastColumnProjection :
    image.ι (X.stableIntervalStepToAbutment (-2) (2 : EInt)) ≫
        B.partialTotalH2LastColumnProjection =
      cokernel.π (X.stableIntervalImageMap (-2) (show (1 : EInt) ≤ 2 by decide)) ≫
        (B.partialTotalStablePageImageCokernelIso 3 (by decide) 2 0
          (by decide) (by decide)).inv := by
  letI := partialTotalStageImageInclusion_isIso B 2 2 (le_refl 2)
  simp only [partialTotalH2LastColumnProjection, Category.assoc, Iso.hom_inv_id_assoc]

instance partialTotalH2LastColumnProjection_epi : Epi (partialTotalH2LastColumnProjection B) := by
  unfold partialTotalH2LastColumnProjection
  infer_instance

end HomologicalComplex₂
