/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialRoosProductComparison
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import Mathlib.CategoryTheory.Limits.Preserves.Finite

/-!
# Right-exact coefficient comparison of the original Roos cokernel

The product comparison and its original difference square induce a cokernel
map. Native preservation of cokernels identifies its source with the image
of the same original sequentialLimOne. Its original quotient projection
characterizes the map and proves tower and coefficient naturality. Product
preservation is needed only for the general invertibility result.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite

universe u v uD vD

namespace CategoryTheory.Limits.SequentialRoos

variable {C : Type u} [Category.{v} C] [Preadditive C]
    [HasCountableProducts C] [HasCokernels C]
    {D : Type uD} [Category.{vD} D] [Preadditive D]
    [HasCountableProducts D] [HasCokernels D]
    (H : C ⥤ D) [H.Additive] [PreservesFiniteColimits H]
    (A : ℕᵒᵖ ⥤ C)

/-- The actual right-exact coefficient map of the original difference cokernel. -/
def cokernelComparison : H.obj (sequentialLimOne A) ⟶ sequentialLimOne (A ⋙ H) :=
  (PreservesCokernel.iso H (sequentialDifference A)).hom ≫
    cokernel.map (H.map (sequentialDifference A)) (sequentialDifference (A ⋙ H))
      (productComparison H A) (productComparison H A) (productComparison_difference H A)

/-- The comparison preserves the original quotient map before any product Iso is asserted. -/
@[reassoc]
theorem cokernelComparison_π :
    H.map (sequentialLimOneπ A) ≫ cokernelComparison H A =
      productComparison H A ≫ sequentialLimOneπ (A ⋙ H) := by
  dsimp only [cokernelComparison, sequentialLimOneπ]
  erw [← Category.assoc, PreservesCokernel.π_iso_hom, cokernel.map, cokernel.π_desc]
  rfl

/-- Native cokernel preservation makes the image of the original quotient map epic. -/
instance mapped_limOneπ_epi : Epi (H.map (sequentialLimOneπ A)) := by
  change Epi (H.map (cokernel.π (sequentialDifference A)))
  have h : H.map (cokernel.π (sequentialDifference A)) =
      cokernel.π (H.map (sequentialDifference A)) ≫
        (PreservesCokernel.iso H (sequentialDifference A)).inv := by
    rw [← PreservesCokernel.π_iso_hom H (sequentialDifference A),
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [h]
  infer_instance

variable {A} {B : ℕᵒᵖ ⥤ C}

/-- Arbitrary tower maps preserve the actual cokernel comparison. -/
@[reassoc]
theorem cokernelComparison_naturality (α : A ⟶ B) :
    H.map (sequentialLimOneMap α) ≫ cokernelComparison H B =
      cokernelComparison H A ≫ sequentialLimOneMap (Functor.whiskerRight α H) := by
  apply (cancel_epi (H.map (sequentialLimOneπ A))).1
  have hR : H.map (sequentialLimOneπ A) ≫
        (cokernelComparison H A ≫ sequentialLimOneMap (Functor.whiskerRight α H)) =
      productComparison H A ≫ sequentialProductMap (Functor.whiskerRight α H) ≫
        sequentialLimOneπ (B ⋙ H) := by
    rw [← Category.assoc, cokernelComparison_π, Category.assoc,
      sequentialLimOneπ_comp_map]
  calc
    H.map (sequentialLimOneπ A) ≫
        (H.map (sequentialLimOneMap α) ≫ cokernelComparison H B) =
      H.map (sequentialLimOneπ A ≫ sequentialLimOneMap α) ≫
        cokernelComparison H B := by rw [H.map_comp, Category.assoc]
    _ = H.map (sequentialProductMap α ≫ sequentialLimOneπ B) ≫
        cokernelComparison H B := by rw [sequentialLimOneπ_comp_map]
    _ = H.map (sequentialProductMap α) ≫ productComparison H B ≫
        sequentialLimOneπ (B ⋙ H) := by
      rw [H.map_comp, Category.assoc, cokernelComparison_π]
    _ = productComparison H A ≫ sequentialProductMap (Functor.whiskerRight α H) ≫
        sequentialLimOneπ (B ⋙ H) := by
      rw [← Category.assoc, productComparison_naturality, Category.assoc]
    _ = H.map (sequentialLimOneπ A) ≫
        (cokernelComparison H A ≫ sequentialLimOneMap (Functor.whiskerRight α H)) := hR.symm

section Transformation

variable {H} {J : C ⥤ D} [J.Additive] [PreservesFiniteColimits J]

/-- A noninvertible transformation of right-exact coefficient functors retains the same map. -/
@[reassoc]
theorem cokernelComparison_transformation (τ : H ⟶ J) (A : ℕᵒᵖ ⥤ C) :
    τ.app (sequentialLimOne A) ≫ cokernelComparison J A =
      cokernelComparison H A ≫ sequentialLimOneMap (Functor.whiskerLeft A τ) := by
  apply (cancel_epi (H.map (sequentialLimOneπ A))).1
  have hR : H.map (sequentialLimOneπ A) ≫
        (cokernelComparison H A ≫ sequentialLimOneMap (Functor.whiskerLeft A τ)) =
      productComparison H A ≫ sequentialProductMap (Functor.whiskerLeft A τ) ≫
        sequentialLimOneπ (A ⋙ J) := by
    rw [← Category.assoc, cokernelComparison_π, Category.assoc,
      sequentialLimOneπ_comp_map]
  calc
    H.map (sequentialLimOneπ A) ≫
        (τ.app (sequentialLimOne A) ≫ cokernelComparison J A) =
      (τ.app (sequentialProduct A) ≫ J.map (sequentialLimOneπ A)) ≫
        cokernelComparison J A := by rw [← Category.assoc, τ.naturality]
    _ = τ.app (sequentialProduct A) ≫ productComparison J A ≫
        sequentialLimOneπ (A ⋙ J) := by rw [Category.assoc, cokernelComparison_π]
    _ = productComparison H A ≫ sequentialProductMap (Functor.whiskerLeft A τ) ≫
        sequentialLimOneπ (A ⋙ J) := by
      rw [← Category.assoc, productComparison_transformation, Category.assoc]
    _ = H.map (sequentialLimOneπ A) ≫
        (cokernelComparison H A ≫ sequentialLimOneMap (Functor.whiskerLeft A τ)) := hR.symm

end Transformation

/-- The original right-exact comparison is natural over the whole category of towers. -/
def cokernelComparisonNatTrans : sequentialLimOneFunctor (C := C) ⋙ H ⟶
    (Functor.whiskeringRight ℕᵒᵖ C D).obj H ⋙ sequentialLimOneFunctor (C := D) where
  app A := cokernelComparison H A
  naturality A B α := cokernelComparison_naturality H α

/-- Preserving only the displayed product earns invertibility of the actual cokernel map. -/
instance cokernelComparison_isIso_of_preserved_product (A : ℕᵒᵖ ⥤ C)
    [PreservesLimit (Discrete.functor (fun m : ℕ => A.obj (op m))) H] :
    IsIso (cokernelComparison H A) := by
  let e := PreservesProduct.iso H (fun m : ℕ => A.obj (op m))
  let e₁ := PreservesCokernel.iso H (sequentialDifference A)
  let e₂ := cokernel.mapIso (H.map (sequentialDifference A))
    (sequentialDifference (A ⋙ H)) e e (by
      have he : e.hom = productComparison H A := by
        change (PreservesProduct.iso H (fun m : ℕ => A.obj (op m))).hom =
          piComparison H (fun m : ℕ => A.obj (op m))
        exact PreservesProduct.iso_hom H _
      erw [he]
      exact productComparison_difference H A)
  change IsIso ((e₁ ≪≫ e₂).hom)
  infer_instance

end CategoryTheory.Limits.SequentialRoos
