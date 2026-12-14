/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ProductTotalTailModelSpectralSequence
public import MathlibExt.Algebra.Homology.ResolutionProductTailFirstPage
public import MathlibExt.Algebra.Homology.SpectralSequence.PointwiseVanishing

/-!
# Negative resolution support of the actual native kernel sequence

The actual negative second-coordinate support of the given bicomplex
makes every negative resolution-degree first-page term zero. The computed
original-tail model and native successor maps retain this support on all
pages, while the other integer degree remains unrestricted.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
  (M : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ)) [M.HasTotal (.down ℤ)]
  (hneg : ∀ i r : ℤ, r < 0 → IsZero ((M.X i).X r))

/-- Every actual native page vanishes in negative resolution degree;
the coefficient degree ranges over all integers. -/
theorem productTotalKernelSpectralSequence_isZero_neg
    (r : ℤ) (hr : 1 ≤ r) (p q : ℤ) (hp : p < 0) :
    IsZero (((productTotalKernelSpectralSequence M hneg).page r hr).X (p, q)) := by
  have hOld := M.dualResolutionTailSpectralSequenceE1_isZero p
    (fun i => hneg i p hp) q
  let e := (SpectralSequence.pageFunctor C
    (fun s => ComplexShape.up' ((s, 1 - s) : ℤ × ℤ)) 1 1 le_rfl).mapIso
      (productTotalSpectralSequenceModelIso M hneg).symm
  have hFirst : IsZero (((productTotalKernelSpectralSequence M hneg).page 1).X (p, q)) :=
    hOld.of_iso ((HomologicalComplex.eval C
      (ComplexShape.up' ((1, 0) : ℤ × ℤ)) (p, q)).mapIso e)
  exact (productTotalKernelSpectralSequence M hneg).isZero_page_X_of_isZero_earlierPage_X
    1 le_rfl r hr (p, q) hFirst

/-- The actual differential out of every negative resolution-degree object is zero. -/
theorem productTotalKernelSpectralSequence_d_eq_zero_neg
    (r : ℤ) (hr : 1 ≤ r) (p q : ℤ) (hp : p < 0) (pq' : ℤ × ℤ) :
    ((productTotalKernelSpectralSequence M hneg).page r hr).d (p, q) pq' = 0 :=
  (productTotalKernelSpectralSequence_isZero_neg M hneg r hr p q hp).eq_of_src _ _

end HomologicalComplex₂
