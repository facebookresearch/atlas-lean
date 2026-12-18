/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialRoosSnakeInput

/-!
# Actual chosen-limit and original cokernel endpoints of the Roos Snake diagram

Native short-complex evaluation preserves the CHOSEN kernel and cokernel.
Its kernel comparisons compose with the existing sequentialLimitKernelIso.
Its cokernel comparisons land in the ORIGINAL sequentialLimOne. All six Isos
retain the actual vertical inclusion or quotient; no endpoint chart is supplied.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite

universe u v

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCountableProducts C]
    [HasLimitsOfShape ℕᵒᵖ C]

instance sequentialLimitFunctor_preservesZeroMorphisms :
    (lim (J := ℕᵒᵖ) (C := C)).PreservesZeroMorphisms where
  map_zero A B := by
    apply limit.hom_ext
    intro n
    change limMap (0 : A ⟶ B) ≫ limit.π B n =
      (0 : limit A ⟶ limit B) ≫ limit.π B n
    rw [limMap_π, CategoryTheory.Limits.zero_comp]
    change limit.π A n ≫ 0 = 0
    exact CategoryTheory.Limits.comp_zero

instance sequentialLimOneFunctor_preservesZeroMorphisms :
    (sequentialLimOneFunctor (C := C)).PreservesZeroMorphisms where
  map_zero A B := by
    apply (cancel_epi (sequentialLimOneπ A)).1
    change sequentialLimOneπ A ≫ sequentialLimOneMap (0 : A ⟶ B) =
      sequentialLimOneπ A ≫ (0 : sequentialLimOne A ⟶ sequentialLimOne B)
    rw [sequentialLimOneπ_comp_map, CategoryTheory.Limits.comp_zero]
    change sequentialProductFunctor.map (0 : A ⟶ B) ≫ sequentialLimOneπ B = 0
    erw [Functor.map_zero, CategoryTheory.Limits.zero_comp]

/-- The actual chosen-limit row of the original tower sequence. -/
abbrev sequentialLimitRow (S : ShortComplex (ℕᵒᵖ ⥤ C)) : ShortComplex C :=
  S.map (lim (J := ℕᵒᵖ) (C := C))

/-- The actual ORIGINAL Roos-cokernel row of the same tower sequence. -/
abbrev sequentialLimOneRow (S : ShortComplex (ℕᵒᵖ ⥤ C)) : ShortComplex C :=
  S.map sequentialLimOneFunctor

variable (S : ShortComplex (ℕᵒᵖ ⥤ C))

/-- The chosen short-complex kernel's left object is the ACTUAL chosen inverse limit. -/
def sequentialRoosKernelLeftIso :
    (kernel (sequentialProductDifferenceMap S)).X₁ ≅ limit S.X₁ :=
  PreservesKernel.iso (ShortComplex.π₁ : ShortComplex C ⥤ C)
      (sequentialProductDifferenceMap S) ≪≫ (sequentialLimitKernelIso S.X₁).symm

/-- The chosen short-complex kernel's middle object is the ACTUAL chosen inverse limit. -/
def sequentialRoosKernelMiddleIso :
    (kernel (sequentialProductDifferenceMap S)).X₂ ≅ limit S.X₂ :=
  PreservesKernel.iso (ShortComplex.π₂ : ShortComplex C ⥤ C)
      (sequentialProductDifferenceMap S) ≪≫ (sequentialLimitKernelIso S.X₂).symm

/-- The chosen short-complex kernel's right object is the ACTUAL chosen inverse limit. -/
def sequentialRoosKernelRightIso :
    (kernel (sequentialProductDifferenceMap S)).X₃ ≅ limit S.X₃ :=
  PreservesKernel.iso (ShortComplex.π₃ : ShortComplex C ⥤ C)
      (sequentialProductDifferenceMap S) ≪≫ (sequentialLimitKernelIso S.X₃).symm

/-- The chosen short-complex cokernel's left object is the ORIGINAL Roos cokernel. -/
def sequentialRoosCokernelLeftIso :
    (cokernel (sequentialProductDifferenceMap S)).X₁ ≅ sequentialLimOne S.X₁ :=
  PreservesCokernel.iso (ShortComplex.π₁ : ShortComplex C ⥤ C)
    (sequentialProductDifferenceMap S)

/-- The chosen short-complex cokernel's middle object is the ORIGINAL Roos cokernel. -/
def sequentialRoosCokernelMiddleIso :
    (cokernel (sequentialProductDifferenceMap S)).X₂ ≅ sequentialLimOne S.X₂ :=
  PreservesCokernel.iso (ShortComplex.π₂ : ShortComplex C ⥤ C)
    (sequentialProductDifferenceMap S)

/-- The chosen short-complex cokernel's right object is the ORIGINAL Roos cokernel. -/
def sequentialRoosCokernelRightIso :
    (cokernel (sequentialProductDifferenceMap S)).X₃ ≅ sequentialLimOne S.X₃ :=
  PreservesCokernel.iso (ShortComplex.π₃ : ShortComplex C ⥤ C)
    (sequentialProductDifferenceMap S)

@[reassoc]
theorem sequentialRoosKernelLeftIso_inv_ι :
    (sequentialRoosKernelLeftIso S).inv ≫ (kernel.ι (sequentialProductDifferenceMap S)).τ₁ =
      sequentialLimitToProduct S.X₁ := by
  let k : kernel (sequentialDifference S.X₁) ⟶
      (kernel (sequentialProductDifferenceMap S)).X₁ :=
    (PreservesKernel.iso (ShortComplex.π₁ : ShortComplex C ⥤ C)
      (sequentialProductDifferenceMap S)).inv
  let a : (kernel (sequentialProductDifferenceMap S)).X₁ ⟶ sequentialProduct S.X₁ :=
    (kernel.ι (sequentialProductDifferenceMap S)).τ₁
  have hk : k ≫ a = kernel.ι (sequentialDifference S.X₁) :=
    PreservesKernel.iso_inv_ι (ShortComplex.π₁ : ShortComplex C ⥤ C)
      (sequentialProductDifferenceMap S)
  change ((sequentialLimitKernelIso S.X₁).hom ≫ k) ≫ a = sequentialLimitToProduct S.X₁
  rw [Category.assoc, hk]
  exact sequentialLimitKernelIso_hom_ι S.X₁

@[reassoc]
theorem sequentialRoosKernelMiddleIso_inv_ι :
    (sequentialRoosKernelMiddleIso S).inv ≫ (kernel.ι (sequentialProductDifferenceMap S)).τ₂ =
      sequentialLimitToProduct S.X₂ := by
  let k : kernel (sequentialDifference S.X₂) ⟶
      (kernel (sequentialProductDifferenceMap S)).X₂ :=
    (PreservesKernel.iso (ShortComplex.π₂ : ShortComplex C ⥤ C)
      (sequentialProductDifferenceMap S)).inv
  let a : (kernel (sequentialProductDifferenceMap S)).X₂ ⟶ sequentialProduct S.X₂ :=
    (kernel.ι (sequentialProductDifferenceMap S)).τ₂
  have hk : k ≫ a = kernel.ι (sequentialDifference S.X₂) :=
    PreservesKernel.iso_inv_ι (ShortComplex.π₂ : ShortComplex C ⥤ C)
      (sequentialProductDifferenceMap S)
  change ((sequentialLimitKernelIso S.X₂).hom ≫ k) ≫ a = sequentialLimitToProduct S.X₂
  rw [Category.assoc, hk]
  exact sequentialLimitKernelIso_hom_ι S.X₂

@[reassoc]
theorem sequentialRoosKernelRightIso_inv_ι :
    (sequentialRoosKernelRightIso S).inv ≫ (kernel.ι (sequentialProductDifferenceMap S)).τ₃ =
      sequentialLimitToProduct S.X₃ := by
  let k : kernel (sequentialDifference S.X₃) ⟶
      (kernel (sequentialProductDifferenceMap S)).X₃ :=
    (PreservesKernel.iso (ShortComplex.π₃ : ShortComplex C ⥤ C)
      (sequentialProductDifferenceMap S)).inv
  let a : (kernel (sequentialProductDifferenceMap S)).X₃ ⟶ sequentialProduct S.X₃ :=
    (kernel.ι (sequentialProductDifferenceMap S)).τ₃
  have hk : k ≫ a = kernel.ι (sequentialDifference S.X₃) :=
    PreservesKernel.iso_inv_ι (ShortComplex.π₃ : ShortComplex C ⥤ C)
      (sequentialProductDifferenceMap S)
  change ((sequentialLimitKernelIso S.X₃).hom ≫ k) ≫ a = sequentialLimitToProduct S.X₃
  rw [Category.assoc, hk]
  exact sequentialLimitKernelIso_hom_ι S.X₃

@[reassoc]
theorem sequentialRoosKernelLeftIso_hom_toProduct :
    (sequentialRoosKernelLeftIso S).hom ≫ sequentialLimitToProduct S.X₁ =
      (kernel.ι (sequentialProductDifferenceMap S)).τ₁ := by
  apply (cancel_epi (sequentialRoosKernelLeftIso S).inv).1
  rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  exact (sequentialRoosKernelLeftIso_inv_ι S).symm

@[reassoc]
theorem sequentialRoosKernelMiddleIso_hom_toProduct :
    (sequentialRoosKernelMiddleIso S).hom ≫ sequentialLimitToProduct S.X₂ =
      (kernel.ι (sequentialProductDifferenceMap S)).τ₂ := by
  apply (cancel_epi (sequentialRoosKernelMiddleIso S).inv).1
  rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  exact (sequentialRoosKernelMiddleIso_inv_ι S).symm

@[reassoc]
theorem sequentialRoosKernelRightIso_hom_toProduct :
    (sequentialRoosKernelRightIso S).hom ≫ sequentialLimitToProduct S.X₃ =
      (kernel.ι (sequentialProductDifferenceMap S)).τ₃ := by
  apply (cancel_epi (sequentialRoosKernelRightIso S).inv).1
  rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  exact (sequentialRoosKernelRightIso_inv_ι S).symm

@[reassoc]
theorem sequentialRoosCokernelLeftIso_π :
    (cokernel.π (sequentialProductDifferenceMap S)).τ₁ ≫
        (sequentialRoosCokernelLeftIso S).hom = sequentialLimOneπ S.X₁ :=
  PreservesCokernel.π_iso_hom (ShortComplex.π₁ : ShortComplex C ⥤ C)
    (sequentialProductDifferenceMap S)

@[reassoc]
theorem sequentialRoosCokernelMiddleIso_π :
    (cokernel.π (sequentialProductDifferenceMap S)).τ₂ ≫
        (sequentialRoosCokernelMiddleIso S).hom = sequentialLimOneπ S.X₂ :=
  PreservesCokernel.π_iso_hom (ShortComplex.π₂ : ShortComplex C ⥤ C)
    (sequentialProductDifferenceMap S)

@[reassoc]
theorem sequentialRoosCokernelRightIso_π :
    (cokernel.π (sequentialProductDifferenceMap S)).τ₃ ≫
        (sequentialRoosCokernelRightIso S).hom = sequentialLimOneπ S.X₃ :=
  PreservesCokernel.π_iso_hom (ShortComplex.π₃ : ShortComplex C ⥤ C)
    (sequentialProductDifferenceMap S)

end CategoryTheory.Limits
