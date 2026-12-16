/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialRoosProductComparison
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import Mathlib.CategoryTheory.Limits.Preserves.Limits

/-!
# The actual chosen-limit coefficient comparison through the original Roos kernel

The native limit.post map always preserves the original limit-to-product
projection. Preservation of ONLY the displayed product and the kernel of the
displayed original difference makes this same canonical map invertible.
The comparison is proved through the existing limit/kernel Iso; no new limit
model or commutation with homology is assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite

universe u v uD vD

namespace CategoryTheory.Limits.SequentialRoos

section ProductFace

variable {C : Type u} [Category.{v} C] [HasCountableProducts C]
    {D : Type uD} [Category.{vD} D] [HasCountableProducts D]
    (H : C ⥤ D) (A : ℕᵒᵖ ⥤ C) [HasLimit A] [HasLimit (A ⋙ H)]

/-- The actual native chosen-limit map preserves the original full product inclusion. -/
@[reassoc]
theorem limitPost_toProduct :
    limit.post A H ≫ sequentialLimitToProduct (A ⋙ H) =
      H.map (sequentialLimitToProduct A) ≫ piComparison H (fun m : ℕ => A.obj (op m)) := by
  apply Pi.hom_ext
  intro m
  erw [Category.assoc, sequentialLimitToProduct_π, limit.post_π,
    Category.assoc, piComparison_comp_π, ← H.map_comp, sequentialLimitToProduct_π]

end ProductFace

section KernelProduct

variable {C : Type u} [Category.{v} C] [Preadditive C]
    [HasCountableProducts C] [HasKernels C]
    {D : Type uD} [Category.{vD} D] [Preadditive D]
    [HasCountableProducts D] [HasKernels D]
    (H : C ⥤ D) [H.Additive] (A : ℕᵒᵖ ⥤ C)
    [HasLimit A] [HasLimit (A ⋙ H)]
    [PreservesLimit (Discrete.functor (fun m : ℕ => A.obj (op m))) H]
    [PreservesLimit (parallelPair (sequentialDifference A) 0) H]

/-- Specified product/kernel preservation earns invertibility of the original limit.post map. -/
theorem limitPost_isIso_of_preserved_roos_product_kernel : IsIso (limit.post A H) := by
  let p := PreservesProduct.iso H (fun m : ℕ => A.obj (op m))
  let e₁ := PreservesKernel.iso H (sequentialDifference A)
  let e₂ := kernel.mapIso (H.map (sequentialDifference A))
    (sequentialDifference (A ⋙ H)) p p (by
      simpa only [p, PreservesProduct.iso_hom] using productComparison_difference H A)
  have h₁ : e₁.hom ≫ kernel.ι (H.map (sequentialDifference A)) =
      H.map (kernel.ι (sequentialDifference A)) := by
    simp only [e₁, PreservesKernel.iso_hom, kernelComparison_comp_ι]
  have h₂ : e₂.hom ≫ kernel.ι (sequentialDifference (A ⋙ H)) =
      kernel.ι (H.map (sequentialDifference A)) ≫ productComparison H A := by
    simp only [e₂, kernel.mapIso_hom, kernel.map, kernel.lift_ι,
      p, PreservesProduct.iso_hom]
  have h₁p : e₁.hom ≫ kernel.ι (H.map (sequentialDifference A)) ≫ productComparison H A =
      H.map (kernel.ι (sequentialDifference A)) ≫ productComparison H A := by
    simpa only [Category.assoc] using congrArg (fun f => f ≫ productComparison H A) h₁
  let e : H.obj (limit A) ≅ limit (A ⋙ H) :=
    H.mapIso (sequentialLimitKernelIso A) ≪≫ e₁ ≪≫ e₂ ≪≫
      (sequentialLimitKernelIso (A ⋙ H)).symm
  have he : e.hom ≫ sequentialLimitToProduct (A ⋙ H) =
      H.map (sequentialLimitToProduct A) ≫ productComparison H A := by
    simp only [e, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc]
    rw [sequentialLimitKernelIso_inv_comp_toProduct, h₂, h₁p,
      ← Category.assoc, ← H.map_comp, sequentialLimitKernelIso_hom_ι]
  have h : limit.post A H = e.hom := by
    apply (cancel_mono (sequentialLimitToProduct (A ⋙ H))).1
    rw [limitPost_toProduct, he] <;> rfl
  rw [h]
  infer_instance

end KernelProduct

end CategoryTheory.Limits.SequentialRoos
