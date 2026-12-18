/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.ProductArrowKernelCokernelNaturality

/-!
# Actual component factorization of native product coefficient comparisons

For F:A→C×D and any original f:X→Y, native kernel/cokernel comparison maps
factor through the actual component charts. Under the native product kernel
chart, the kernel comparison components are the original first/second projected
coefficient comparisons; the cokernel dual uses the actual projection direction.
No original Mono/Epi hypothesis, component preservation or expected comparison
model is assumed. This generalizes the earlier dropped-map criterion using actual
universal properties rather than a new coefficient or product factory.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Limits

universe uA vA uC vC uD vD

variable {A : Type uA} [Category.{vA} A] [HasZeroMorphisms A]
  {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
  [HasZeroMorphisms (C × D)]
  (F : A ⥤ C × D) [F.PreservesZeroMorphisms]
  {X Y : A} (f : X ⟶ Y)

attribute [local instance] prod_fst_preservesZero prod_snd_preservesZero

section Kernel

variable [HasKernel f] [HasKernel (F.map f)] [HasKernel (F.map f).1] [HasKernel (F.map f).2]

/-- **Native product kernel comparison has the actual projected coefficient components.**
For F,f and indicated native original/image kernels, compose κF with the
actual productArrowKernelIso(Ff). Its two component maps are native κfstF and
κsndF, proven by original inclusion characteristics and native component kernel
cancellation. No expected product comparison model or kernel preservation is assumed.

Source: derived here.
-/
theorem kernelComparison_product_component_factorization :
    kernelComparison f F ≫ (productArrowKernelIso (F.map f)).hom =
      ((kernelComparison f (F ⋙ CategoryTheory.Prod.fst C D),
        kernelComparison f (F ⋙ CategoryTheory.Prod.snd C D)) :
          F.obj (kernel f) ⟶ (kernel (F.map f).1,kernel (F.map f).2)) := by
  apply Prod.ext
  · apply (cancel_mono (kernel.ι (F.map f).1)).mp
    have h := congrArg Prod.fst (productArrowKernelIso_hom_ι (F.map f))
    simpa only [Category.assoc, kernelComparison_comp_ι, h] using
      congrArg Prod.fst (kernelComparison_comp_ι f F)
  · apply (cancel_mono (kernel.ι (F.map f).2)).mp
    have h := congrArg Prod.snd (productArrowKernelIso_hom_ι (F.map f))
    simpa only [Category.assoc, kernelComparison_comp_ι, h] using
      congrArg Prod.snd (kernelComparison_comp_ι f F)

end Kernel

section Cokernel

variable [HasCokernel f] [HasCokernel (F.map f)]
  [HasCokernel (F.map f).1] [HasCokernel (F.map f).2]

/-- **Native product cokernel comparison has the actual projected coefficient components.**
For F,f and actual cokernels, original κF is the product chart followed by
native κfstF,κsndF. Native original projections and actual component chart
characteristics earn the factorization without original epi, coefficient preservation
or expected quotient-model comparison hypotheses.

Source: derived here.
-/
theorem cokernelComparison_product_component_factorization :
    cokernelComparison f F = (productArrowCokernelIso (F.map f)).hom ≫
      ((cokernelComparison f (F ⋙ CategoryTheory.Prod.fst C D),
        cokernelComparison f (F ⋙ CategoryTheory.Prod.snd C D)) :
          (cokernel (F.map f).1,cokernel (F.map f).2) ⟶ F.obj (cokernel f)) := by
  apply (cancel_epi (cokernel.π (F.map f))).mp
  rw [← Category.assoc, productArrowCokernelIso_π_hom, π_comp_cokernelComparison]
  apply Prod.ext
  · exact (π_comp_cokernelComparison f (F ⋙ CategoryTheory.Prod.fst C D)).symm
  · exact (π_comp_cokernelComparison f (F ⋙ CategoryTheory.Prod.snd C D)).symm

end Cokernel

end CategoryTheory.Limits
