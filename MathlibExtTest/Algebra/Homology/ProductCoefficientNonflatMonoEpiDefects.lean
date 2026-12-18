/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.ProductComparisonNativeMonoEpiDefects
public import MathlibExtTest.Algebra.Homology.ProductExtendCoextendComparisonTests

/-!
# Actual weak native comparison defects under paired nonflat coefficients

For P=(extendZ→Mod2,coextendZ→Mod2), original×2 has an extension kernel
comparison that is not epi, and original q:Z→Mod2 has a coextension
cokernel comparison that is not mono. The actual component charts convert
these into weak product comparison defects, stronger than merely noninvertibility.
No expected product kernel/cokernel model, comparison failure or arbitrary
coefficient exactness premise is introduced.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace MathlibExtTest.ProductCoefficientNonflatMonoEpiDefects

open MathlibExtTest.ProductExtendCoextendComparison

variable [HasZeroMorphisms (ModuleCat.{0} (ZMod 2) × ModuleCat.{0} (ZMod 2))]
  [HasZeroObject (ModuleCat.{0} (ZMod 2))]
  [P.PreservesZeroMorphisms]

/-- **The actual paired coefficient product kernel comparison cannot be epi on original×2.**
The extension component's original nonzero tensor witness gives κker non-epi.
If product κker were epi, composing with its actual component chart and
projecting to the first component would give that forbidden epi. This retains
original native comparison maps and requires no expected product kernel model.

Source: derived here.
-/
theorem product_original_two_kernelComparison_not_epi
    [HasKernel (P.map MathlibExtTest.NonflatCokernelComparisonKernelContrast.f)] :
    ¬ Epi (kernelComparison MathlibExtTest.NonflatCokernelComparisonKernelContrast.f P) := by
  intro h
  letI := h
  have hc : Epi (kernelComparison MathlibExtTest.NonflatCokernelComparisonKernelContrast.f P ≫
      (productArrowKernelIso (P.map
        MathlibExtTest.NonflatCokernelComparisonKernelContrast.f)).hom) := inferInstance
  rw [kernelComparison_product_component_factorization] at hc
  have h1 := (epi_product_arrow_iff _).mp hc
  exact not_epi_kernelComparison_of_not_mono_map
    MathlibExtTest.NonflatCokernelComparisonKernelContrast.E
    MathlibExtTest.NonflatCokernelComparisonKernelContrast.f
    MathlibExtTest.NonflatCokernelComparisonKernelContrast.original_image_not_mono h1.1

/-- **The actual paired coefficient product cokernel comparison cannot be mono on original q.**
Coextension's actual missing identity-Hom preimage makes κcoker nonmono.
If product κcoker were mono, its inverse component chart and product-arrow
mono test would force the coextension component comparison mono. This preserves
actual original coefficient/cokernel directions without expected model or outcome premises.

Source: derived here.
-/
theorem product_original_q_cokernelComparison_not_mono
    [HasCokernel (P.map (ModuleCat.ofHom MathlibExtTest.CoextendModTwoCokernelComparison.q))] :
    ¬ Mono (cokernelComparison (ModuleCat.ofHom MathlibExtTest.CoextendModTwoCokernelComparison.q)
      P) := by
  intro h
  letI := h
  have hc : Mono ((productArrowCokernelIso (P.map
      (ModuleCat.ofHom MathlibExtTest.CoextendModTwoCokernelComparison.q))).inv ≫
      cokernelComparison (ModuleCat.ofHom MathlibExtTest.CoextendModTwoCokernelComparison.q) P) :=
        inferInstance
  rw [cokernelComparison_product_component_factorization, ← Category.assoc,
    Iso.inv_hom_id, Category.id_comp] at hc
  have h2 := (mono_product_arrow_iff _).mp hc
  exact MathlibExtTest.CoextendModTwoCokernelComparison.coextended_q_cokernelComparison_not_mono
    h2.2

end MathlibExtTest.ProductCoefficientNonflatMonoEpiDefects
