/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.DiagramLemmas.ImageCompCokernelMonic
public import MathlibExt.Algebra.Homology.ProductTotalFiniteDetectorNaturality

/-!
# The image presentation of an original integer product-tail window

The inclusion of an original product tail into its chosen total is monic.
It therefore presents each finite window as the quotient of its two nested
images. The comparison retains the original quotient projection and the
actual degreewise section, and its homology reader uses those same maps.

Original integer bicomplex maps commute with this presentation. The comparison
is at the level of cochain complexes; it assumes no monomorphism of a map on
homology and no identification with a different total or spectral sequence.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
  (M : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ)) [M.HasTotal (.down ℤ)]

/-- The original tail inclusion supplies the monic outer arrow of the image window. -/
def productTotalWindowImageIso (a b : ℤ) (hab : a ≤ b) :
    cokernel (M.dualResolutionTailMap a b hab) ≅
      cokernel (imageCompMap (M.dualResolutionTailMap a b hab)
        (M.dualResolutionTailInclusion a)) :=
  imageCompCokernelMonoIso (M.dualResolutionTailMap a b hab)
    (M.dualResolutionTailInclusion a)

/-- The image-window comparison reads the original quotient projection. -/
@[reassoc]
theorem productTotalWindowImageIso_π (a b : ℤ) (hab : a ≤ b) :
    cokernel.π (M.dualResolutionTailMap a b hab) ≫
        (productTotalWindowImageIso M a b hab).hom =
      factorThruImage (M.dualResolutionTailInclusion a) ≫
        cokernel.π (imageCompMap (M.dualResolutionTailMap a b hab)
          (M.dualResolutionTailInclusion a)) :=
  imageCompCokernelMonoIso_π _ _

/-- The computed degreewise section recovers the same image-window chart. -/
theorem productTotalWindowDegreeSection_image (a b : ℤ) (hab : a ≤ b) (n : ℤ) :
    productTotalWindowDegreeSection M a b hab n ≫
        (factorThruImage (M.dualResolutionTailInclusion a) ≫
          cokernel.π (imageCompMap (M.dualResolutionTailMap a b hab)
            (M.dualResolutionTailInclusion a))).f n =
      (productTotalWindowImageIso M a b hab).hom.f n := by
  rw [← productTotalWindowImageIso_π]
  simp only [HomologicalComplex.comp_f, ← Category.assoc,
    productTotalWindowDegreeSection_projection, Category.id_comp]

/-- The original finite homology projection is unchanged by the image presentation. -/
@[reassoc]
theorem productTotalWindowImageIso_homology_projection
    (a b : ℤ) (hab : a ≤ b) (n : ℤ) :
    homologyMap (cokernel.π (M.dualResolutionTailMap a b hab)) n ≫
        homologyMap (productTotalWindowImageIso M a b hab).hom n =
      homologyMap (factorThruImage (M.dualResolutionTailInclusion a) ≫
        cokernel.π (imageCompMap (M.dualResolutionTailMap a b hab)
          (M.dualResolutionTailInclusion a))) n := by
  rw [← homologyMap_comp, productTotalWindowImageIso_π]

variable {M} {N : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ)}
  [N.HasTotal (.down ℤ)]

/-- Native coefficient maps preserve the original window and its image presentation. -/
@[reassoc]
theorem productTotalWindowImageIso_coefficient (w : N ⟶ M)
    (a b : ℤ) (hab : a ≤ b) :
    productTotalWindowCoefficient w a b hab ≫
        (productTotalWindowImageIso N a b hab).hom =
      (productTotalWindowImageIso M a b hab).hom ≫
        imageCompCokernelMap (M.dualResolutionTailMap a b hab)
          (M.dualResolutionTailInclusion a) (N.dualResolutionTailMap a b hab)
          (N.dualResolutionTailInclusion a) (dualResolutionTailHom w b)
          (dualResolutionTailHom w a) (oppositeTotalMap w)
          (dualResolutionTailHom_cutoff w hab).symm
          (dualResolutionTailHom_inclusion w a).symm := by
  simpa only [productTotalWindowCoefficient, productTotalWindowImageIso] using
    imageCompCokernelMonoIso_naturality (M.dualResolutionTailMap a b hab)
      (M.dualResolutionTailInclusion a) (N.dualResolutionTailMap a b hab)
      (N.dualResolutionTailInclusion a) (dualResolutionTailHom w b)
      (dualResolutionTailHom w a) (oppositeTotalMap w)
      (dualResolutionTailHom_cutoff w hab).symm
      (dualResolutionTailHom_inclusion w a).symm

end HomologicalComplex₂
