/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

public import Mathlib.Algebra.Homology.SpectralObject.Page
public import Mathlib.CategoryTheory.Subobject.Basic

/-!
# The actual boundary image of a spectral-object page

The kernel of the native page projection, included in the first
relative cohomology object, is the image of the original connecting
morphism from the enlarged right interval. The farther left interval
is retained in the kernel model but disappears from its included image.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows

universe u v uI vI

namespace CategoryTheory.Abelian.SpectralObject

variable {D : Type u} [Category.{v} D] [Abelian D]
  {I : Type uI} [Category.{vI} I] (X : SpectralObject D I)
  {i j k l : I} (f : i ⟶ j) (g : j ⟶ k) (h : k ⟶ l)
  (n₀ n₁ n₂ : ℤ) (hn₁ : n₀ + 1 = n₁) (hn₂ : n₁ + 1 = n₂)

/-- The native page boundary kernel is the image of the actual
connecting morphism into the finite cycle object. -/
def pageBoundaryKernelIsoImage :
    kernel (X.πE f g h n₀ n₁ n₂ hn₁ hn₂) ≅
      image (X.δToCycles f g h n₀ n₁ hn₁) := by
  let S := X.cokernelSequenceCyclesE f g h n₀ n₁ n₂ hn₁ hn₂
  have hS : S.Exact := X.cokernelSequenceCyclesE_exact f g h n₀ n₁ n₂ hn₁ hn₂
  letI := hS.isIso_imageToKernel'
  exact (asIso (CategoryTheory.imageToKernel' S.f S.g S.zero)).symm

@[reassoc]
theorem pageBoundaryKernelIsoImage_ι :
    (X.pageBoundaryKernelIsoImage f g h n₀ n₁ n₂ hn₁ hn₂).hom ≫
      image.ι (X.δToCycles f g h n₀ n₁ hn₁) =
        kernel.ι (X.πE f g h n₀ n₁ n₂ hn₁ hn₂) := by
  let S := X.cokernelSequenceCyclesE f g h n₀ n₁ n₂ hn₁ hn₂
  have hS : S.Exact := X.cokernelSequenceCyclesE_exact f g h n₀ n₁ n₂ hn₁ hn₂
  letI := hS.isIso_imageToKernel'
  apply (cancel_epi (asIso (CategoryTheory.imageToKernel' S.f S.g S.zero)).hom).1
  simp only [pageBoundaryKernelIsoImage, Category.assoc, Iso.hom_inv_id_assoc,
    asIso_hom, CategoryTheory.imageToKernel', kernel.lift_ι]

/-- Including the native boundary kernel into the original middle
interval gives exactly the image of the original connecting map. -/
theorem pageBoundarySubobject_eq_connecting_image :
    Subobject.mk (kernel.ι (X.πE f g h n₀ n₁ n₂ hn₁ hn₂) ≫ X.iCycles f g n₁) =
      Subobject.mk (image.ι (X.δ g h n₀ n₁ hn₁)) := by
  let t := X.δToCycles f g h n₀ n₁ hn₁
  let e := X.pageBoundaryKernelIsoImage f g h n₀ n₁ n₂ hn₁ hn₂
  let b := kernel.ι (X.πE f g h n₀ n₁ n₂ hn₁ hn₂) ≫ X.iCycles f g n₁
  have hfac : factorThruImage t ≫ e.inv ≫ b = X.δ g h n₀ n₁ hn₁ := by
    dsimp only [b]
    rw [← Category.assoc e.inv, ← X.pageBoundaryKernelIsoImage_ι f g h n₀ n₁ n₂ hn₁ hn₂,
      e.inv_hom_id_assoc, ← Category.assoc, image.fac,
      X.δToCycles_iCycles]
  letI : Epi (factorThruImage t ≫ e.inv) := inferInstance
  letI : Mono b := by dsimp only [b]; infer_instance
  letI : IsIso (image.preComp (factorThruImage t ≫ e.inv) b) :=
    isIso_of_mono_of_epi _
  let e' := (image.eqToIso hfac).symm ≪≫
    asIso (image.preComp (factorThruImage t ≫ e.inv) b) ≪≫ imageMonoIsoSource b
  apply Subobject.mk_eq_mk_of_comm _ _ e'.symm
  apply (cancel_epi e'.hom).1
  simp only [e', Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.hom_inv_id_assoc, imageMonoIsoSource_hom_self,
    asIso_hom, image.preComp_ι, image.eq_fac]

end CategoryTheory.Abelian.SpectralObject
