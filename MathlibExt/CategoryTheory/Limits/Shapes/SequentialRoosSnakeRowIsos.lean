/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialRoosSnakePoints

/-!
# The actual limit and original Roos-cokernel rows

The six native point comparisons preserve the ORIGINAL vertical inclusions
and quotients. Those faces and the original limit/product/limOne naturality
therefore make the two row comparisons isomorphisms of short complexes.
No exactness of either row is assumed here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite

universe u v

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCountableProducts C]
    [HasLimitsOfShape ℕᵒᵖ C] (S : ShortComplex (ℕᵒᵖ ⥤ C))

/-- The native kernel row is the ACTUAL chosen-limit short complex. -/
def sequentialRoosKernelRowIso :
    kernel (sequentialProductDifferenceMap S) ≅ sequentialLimitRow S := by
  refine ShortComplex.isoMk (sequentialRoosKernelLeftIso S)
    (sequentialRoosKernelMiddleIso S) (sequentialRoosKernelRightIso S) ?_ ?_
  · change (sequentialRoosKernelLeftIso S).hom ≫ limMap S.f =
      (kernel (sequentialProductDifferenceMap S)).f ≫
        (sequentialRoosKernelMiddleIso S).hom
    apply (cancel_mono (sequentialLimitToProduct S.X₂)).1
    erw [Category.assoc, ← sequentialLimitToProduct_naturality,
      ← Category.assoc, sequentialRoosKernelLeftIso_hom_toProduct,
      Category.assoc, sequentialRoosKernelMiddleIso_hom_toProduct]
    exact (kernel.ι (sequentialProductDifferenceMap S)).comm₁₂
  · change (sequentialRoosKernelMiddleIso S).hom ≫ limMap S.g =
      (kernel (sequentialProductDifferenceMap S)).g ≫
        (sequentialRoosKernelRightIso S).hom
    apply (cancel_mono (sequentialLimitToProduct S.X₃)).1
    erw [Category.assoc, ← sequentialLimitToProduct_naturality,
      ← Category.assoc, sequentialRoosKernelMiddleIso_hom_toProduct,
      Category.assoc, sequentialRoosKernelRightIso_hom_toProduct]
    exact (kernel.ι (sequentialProductDifferenceMap S)).comm₂₃

/-- The native cokernel row is the ORIGINAL sequentialLimOne short complex. -/
def sequentialRoosCokernelRowIso :
    cokernel (sequentialProductDifferenceMap S) ≅ sequentialLimOneRow S := by
  refine ShortComplex.isoMk (sequentialRoosCokernelLeftIso S)
    (sequentialRoosCokernelMiddleIso S) (sequentialRoosCokernelRightIso S) ?_ ?_
  · haveI : Epi (cokernel.π (sequentialProductDifferenceMap S)).τ₁ := by
      have hπ : (cokernel.π (sequentialProductDifferenceMap S)).τ₁ =
          sequentialLimOneπ S.X₁ ≫ (sequentialRoosCokernelLeftIso S).inv := by
        erw [← sequentialRoosCokernelLeftIso_π S, Category.assoc,
          Iso.hom_inv_id, Category.comp_id]
      rw [hπ]
      exact (epi_comp_iff_of_isIso (sequentialLimOneπ S.X₁)
        (sequentialRoosCokernelLeftIso S).inv).2 (by
          change Epi (cokernel.π (sequentialDifference S.X₁))
          infer_instance)
    change (sequentialRoosCokernelLeftIso S).hom ≫ sequentialLimOneMap S.f =
      (cokernel (sequentialProductDifferenceMap S)).f ≫
        (sequentialRoosCokernelMiddleIso S).hom
    apply (cancel_epi (cokernel.π (sequentialProductDifferenceMap S)).τ₁).1
    erw [← Category.assoc, sequentialRoosCokernelLeftIso_π, sequentialLimOneπ_comp_map,
      ← Category.assoc, (cokernel.π (sequentialProductDifferenceMap S)).comm₁₂,
      Category.assoc, sequentialRoosCokernelMiddleIso_π]
    rfl
  · haveI : Epi (cokernel.π (sequentialProductDifferenceMap S)).τ₂ := by
      have hπ : (cokernel.π (sequentialProductDifferenceMap S)).τ₂ =
          sequentialLimOneπ S.X₂ ≫ (sequentialRoosCokernelMiddleIso S).inv := by
        erw [← sequentialRoosCokernelMiddleIso_π S, Category.assoc,
          Iso.hom_inv_id, Category.comp_id]
      rw [hπ]
      exact (epi_comp_iff_of_isIso (sequentialLimOneπ S.X₂)
        (sequentialRoosCokernelMiddleIso S).inv).2 (by
          change Epi (cokernel.π (sequentialDifference S.X₂))
          infer_instance)
    change (sequentialRoosCokernelMiddleIso S).hom ≫ sequentialLimOneMap S.g =
      (cokernel (sequentialProductDifferenceMap S)).g ≫
        (sequentialRoosCokernelRightIso S).hom
    apply (cancel_epi (cokernel.π (sequentialProductDifferenceMap S)).τ₂).1
    erw [← Category.assoc, sequentialRoosCokernelMiddleIso_π, sequentialLimOneπ_comp_map,
      ← Category.assoc, (cokernel.π (sequentialProductDifferenceMap S)).comm₂₃,
      Category.assoc, sequentialRoosCokernelRightIso_π]
    rfl

@[simp]
theorem sequentialRoosKernelRowIso_hom_τ₁ :
    (sequentialRoosKernelRowIso S).hom.τ₁ = (sequentialRoosKernelLeftIso S).hom := rfl

@[simp]
theorem sequentialRoosKernelRowIso_hom_τ₂ :
    (sequentialRoosKernelRowIso S).hom.τ₂ = (sequentialRoosKernelMiddleIso S).hom := rfl

@[simp]
theorem sequentialRoosKernelRowIso_hom_τ₃ :
    (sequentialRoosKernelRowIso S).hom.τ₃ = (sequentialRoosKernelRightIso S).hom := rfl

@[simp]
theorem sequentialRoosKernelRowIso_inv_τ₂ :
    (sequentialRoosKernelRowIso S).inv.τ₂ = (sequentialRoosKernelMiddleIso S).inv := rfl

@[simp]
theorem sequentialRoosKernelRowIso_inv_τ₃ :
    (sequentialRoosKernelRowIso S).inv.τ₃ = (sequentialRoosKernelRightIso S).inv := rfl

@[simp]
theorem sequentialRoosCokernelRowIso_hom_τ₁ :
    (sequentialRoosCokernelRowIso S).hom.τ₁ = (sequentialRoosCokernelLeftIso S).hom := rfl

@[simp]
theorem sequentialRoosCokernelRowIso_hom_τ₂ :
    (sequentialRoosCokernelRowIso S).hom.τ₂ = (sequentialRoosCokernelMiddleIso S).hom := rfl

@[simp]
theorem sequentialRoosCokernelRowIso_hom_τ₃ :
    (sequentialRoosCokernelRowIso S).hom.τ₃ = (sequentialRoosCokernelRightIso S).hom := rfl

end CategoryTheory.Limits
