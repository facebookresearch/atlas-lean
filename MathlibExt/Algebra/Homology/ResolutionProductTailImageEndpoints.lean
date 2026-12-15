/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ProductTotalOriginalLowerColumnBound
public import MathlibExt.Algebra.Homology.ResolutionProductTailZeroIso
meta import Lean.Elab.Tactic.Omega

/-!
# Original tail-image endpoints and the bounded lowest infinity edge

The current native tail-zero inclusion gives the full original image at
cutoff zero. Lower first-axis support gives a zero upper image in each
degree. At the lowest supported degree, these two endpoints identify the
actual image-step cokernel and hence genuine infinity with SAME total
homology. The construction uses original tail inclusions throughout.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open HomologicalComplex₂.ResolutionProductTailCommonBoundary CategoryTheory.SpectralSequence

universe u v

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
    (M : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ)) [M.HasTotal (.down ℤ)]
    (hneg : ∀ i r : ℤ, r < 0 → IsZero ((M.X i).X r))

/-- The current original cutoff-zero homology image has its monic total inclusion as an Iso. -/
def originalTailZeroImageIso (n : ℤ) : imagePiece M 0 n ≅ M.dualResolutionTotal.homology n := by
  letI : IsIso (M.dualResolutionTailInclusion 0) := isIso_dualResolutionTailInclusion_zero M hneg
  letI : IsIso (toTotal M 0 n) := by dsimp only [toTotal]; infer_instance
  letI : Epi (image.ι (toTotal M 0 n)) := epi_of_epi_fac (image.fac (toTotal M 0 n))
  letI : IsIso (image.ι (toTotal M 0 n)) := isIso_of_mono_of_epi _
  exact asIso (image.ι (toTotal M 0 n))

/-- The Iso keeps the ORIGINAL inclusion into total homology. -/
theorem originalTailZeroImageIso_hom (n : ℤ) :
    (originalTailZeroImageIso M hneg n).hom = image.ι (toTotal M 0 n) := rfl

variable [HasCountableProducts C] [LocallySmall.{v} C] [WellPowered.{v} C]
    [HasWidePullbacks.{v} C] [HasCoproducts.{v} C]
    (b : ℤ) (hbelow : ∀ i r : ℤ, i < b → IsZero ((M.X i).X r))

include hneg hbelow

/-- Actual original images have full zero cutoff and a degreewise finite zero upper endpoint. -/
theorem originalTailImage_lower_endpoints (n : ℤ) :
    IsIso (image.ι (toTotal M 0 n)) ∧ IsZero (imagePiece M (n - b + 1) n) := by
  refine ⟨?_, productTotalOriginalImage_isZero_of_lower_columns M b hbelow
    (n - b + 1) n (by omega)⟩
  change IsIso (originalTailZeroImageIso M hneg n).hom
  infer_instance

/-- The lowest ORIGINAL image grade is SAME product-total homology. -/
def originalTailLowestGradeIso : grade M 0 b ≅ M.dualResolutionTotal.homology b := by
  have hz := productTotalOriginalImage_isZero_of_lower_columns M b hbelow 1 b (by omega)
  letI : IsIso (cokernel.π (imageStep M 0 b)) := cokernel.π_of_zero (hz.eq_zero_of_src _)
  exact (asIso (cokernel.π (imageStep M 0 b))).symm ≪≫ originalTailZeroImageIso M hneg b

/-- The lowest ORIGINAL quotient preserves its inclusion into total homology. -/
@[reassoc]
theorem originalTailLowestGradeIso_π :
    cokernel.π (imageStep M 0 b) ≫ (originalTailLowestGradeIso M hneg b hbelow).hom =
      image.ι (toTotal M 0 b) := by
  have hz := productTotalOriginalImage_isZero_of_lower_columns M b hbelow 1 b (by omega)
  letI : IsIso (cokernel.π (imageStep M 0 b)) := cokernel.π_of_zero (hz.eq_zero_of_src _)
  change cokernel.π (imageStep M 0 b) ≫ inv (cokernel.π (imageStep M 0 b)) ≫
    (originalTailZeroImageIso M hneg b).hom = _
  rw [← Category.assoc, IsIso.hom_inv_id, Category.id_comp, originalTailZeroImageIso_hom]

/-- CURRENT genuine infinity has the lowest edge to SAME original total homology. -/
def originalTailBoundedBelowLowestEdgeIso :
    initialPageInfinity M.dualResolutionTailSpectralSequence (0, b) ≅
      M.dualResolutionTotal.homology b := by
  let e : initialPageInfinity M.dualResolutionTailSpectralSequence (0, b) ≅ grade M 0 b := by
    simpa only [zero_add] using productTotalOriginalLowerColumnInfinityGradeIso M b hbelow hneg 0 b
  exact e ≪≫ originalTailLowestGradeIso M hneg b hbelow

end HomologicalComplex₂
