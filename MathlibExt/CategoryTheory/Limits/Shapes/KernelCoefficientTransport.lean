/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# **Coefficient naturality of kernel and cokernel comparisons**

For a natural transformation \(\tau:F\to G\), the canonical kernel and cokernel
comparison maps commute with the induced maps of the corresponding commutative
square. These map equations require preservation of zero morphisms. Their
isomorphism forms require preservation of the displayed kernel or cokernel only.

Source: derived here.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe uC vC uD vD

namespace CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {F G H : C ⥤ D}
  [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] [H.PreservesZeroMorphisms]
  {X Y : C}

/-- The kernel comparison commutes with a coefficient transformation without exactness. -/
@[reassoc]
theorem kernelComparison_coefficient (τ : F ⟶ G) (f : X ⟶ Y) :
    τ.app (kernel f) ≫ kernelComparison f G =
      kernelComparison f F ≫ kernel.map (F.map f) (G.map f)
        (τ.app X) (τ.app Y) (τ.naturality f) := by
  apply (cancel_mono (kernel.ι (G.map f))).1
  simp only [Category.assoc, kernelComparison_comp_ι, kernelComparison_comp_ι_assoc,
    kernel.map, kernel.lift_ι, kernel.lift_ι_assoc]
  exact (τ.naturality (kernel.ι f)).symm

/-- The cokernel comparison commutes with a coefficient transformation without exactness. -/
@[reassoc]
theorem cokernelComparison_coefficient (τ : F ⟶ G) (f : X ⟶ Y) :
    cokernel.map (F.map f) (G.map f) (τ.app X) (τ.app Y) (τ.naturality f) ≫
        cokernelComparison f G =
      cokernelComparison f F ≫ τ.app (cokernel f) := by
  apply (cancel_epi (cokernel.π (F.map f))).1
  simp only [Category.assoc, π_comp_cokernelComparison, π_comp_cokernelComparison_assoc,
    cokernel.map, cokernel.π_desc, cokernel.π_desc_assoc]
  exact (τ.naturality (cokernel.π f)).symm

/-- Preservation of the displayed kernel gives the same forward comparison square. -/
@[reassoc]
theorem preservesKernel_iso_coefficient (τ : F ⟶ G) (f : X ⟶ Y)
    [PreservesLimit (parallelPair f 0) F] [PreservesLimit (parallelPair f 0) G] :
    τ.app (kernel f) ≫ (PreservesKernel.iso G f).hom =
      (PreservesKernel.iso F f).hom ≫ kernel.map (F.map f) (G.map f)
        (τ.app X) (τ.app Y) (τ.naturality f) := by
  simpa only [PreservesKernel.iso_hom] using kernelComparison_coefficient τ f

/-- The inverse kernel comparisons retain the original coefficient components. -/
@[reassoc]
theorem preservesKernel_iso_inv_coefficient (τ : F ⟶ G) (f : X ⟶ Y)
    [PreservesLimit (parallelPair f 0) F] [PreservesLimit (parallelPair f 0) G] :
    kernel.map (F.map f) (G.map f) (τ.app X) (τ.app Y) (τ.naturality f) ≫
        (PreservesKernel.iso G f).inv =
      (PreservesKernel.iso F f).inv ≫ τ.app (kernel f) := by
  have h := congrArg
    (fun t => (PreservesKernel.iso F f).inv ≫ t ≫ (PreservesKernel.iso G f).inv)
    (preservesKernel_iso_coefficient τ f)
  simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id]
    using h.symm

/-- Preservation of the displayed cokernel gives the inverse comparison square. -/
@[reassoc]
theorem preservesCokernel_iso_inv_coefficient (τ : F ⟶ G) (f : X ⟶ Y)
    [PreservesColimit (parallelPair f 0) F] [PreservesColimit (parallelPair f 0) G] :
    (PreservesCokernel.iso F f).inv ≫ τ.app (cokernel f) =
      cokernel.map (F.map f) (G.map f) (τ.app X) (τ.app Y) (τ.naturality f) ≫
        (PreservesCokernel.iso G f).inv := by
  simpa only [PreservesCokernel.iso_inv] using (cokernelComparison_coefficient τ f).symm

/-- The forward cokernel comparisons retain the original coefficient components. -/
@[reassoc]
theorem preservesCokernel_iso_coefficient (τ : F ⟶ G) (f : X ⟶ Y)
    [PreservesColimit (parallelPair f 0) F] [PreservesColimit (parallelPair f 0) G] :
    τ.app (cokernel f) ≫ (PreservesCokernel.iso G f).hom =
      (PreservesCokernel.iso F f).hom ≫ cokernel.map (F.map f) (G.map f)
        (τ.app X) (τ.app Y) (τ.naturality f) := by
  have h := congrArg
    (fun t => (PreservesCokernel.iso F f).hom ≫ t ≫ (PreservesCokernel.iso G f).hom)
    (preservesCokernel_iso_inv_coefficient τ f)
  simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id] using h

/-- The induced kernel maps retain vertical coefficient composition. -/
@[reassoc]
theorem kernel_map_coefficient_comp (τ : F ⟶ G) (σ : G ⟶ H) (f : X ⟶ Y) :
    kernel.map (F.map f) (H.map f) ((τ ≫ σ).app X) ((τ ≫ σ).app Y)
        ((τ ≫ σ).naturality f) =
      kernel.map (F.map f) (G.map f) (τ.app X) (τ.app Y) (τ.naturality f) ≫
        kernel.map (G.map f) (H.map f) (σ.app X) (σ.app Y) (σ.naturality f) := by
  apply (cancel_mono (kernel.ι (H.map f))).1
  simp only [kernel.map, kernel.lift_ι, kernel.lift_ι_assoc, NatTrans.comp_app,
    Category.assoc]

/-- The induced cokernel maps retain vertical coefficient composition. -/
@[reassoc]
theorem cokernel_map_coefficient_comp (τ : F ⟶ G) (σ : G ⟶ H) (f : X ⟶ Y) :
    cokernel.map (F.map f) (H.map f) ((τ ≫ σ).app X) ((τ ≫ σ).app Y)
        ((τ ≫ σ).naturality f) =
      cokernel.map (F.map f) (G.map f) (τ.app X) (τ.app Y) (τ.naturality f) ≫
        cokernel.map (G.map f) (H.map f) (σ.app X) (σ.app Y) (σ.naturality f) := by
  apply (cancel_epi (cokernel.π (F.map f))).1
  simp only [cokernel.map, cokernel.π_desc, cokernel.π_desc_assoc, NatTrans.comp_app,
    Category.assoc]

end CategoryTheory.Limits
