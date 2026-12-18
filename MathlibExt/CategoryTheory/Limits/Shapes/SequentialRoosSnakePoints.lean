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
    rw [limMap_π, zero_comp]
    change limit.π A n ≫ 0 = 0
    exact comp_zero

instance sequentialLimOneFunctor_preservesZeroMorphisms :
    (sequentialLimOneFunctor (C := C)).PreservesZeroMorphisms where
  map_zero A B := by
    apply (cancel_epi (sequentialLimOneπ A)).1
    rw [sequentialLimOneπ_comp_map, comp_zero]
    change sequentialProductFunctor.map (0 : A ⟶ B) ≫ sequentialLimOneπ B = 0
    rw [Functor.map_zero, zero_comp]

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
  simp only [sequentialRoosKernelLeftIso, Iso.trans_inv, Iso.symm_inv, Category.assoc,
    PreservesKernel.iso_inv_ι, sequentialLimitKernelIso_hom_ι]

@[reassoc]
theorem sequentialRoosKernelMiddleIso_inv_ι :
    (sequentialRoosKernelMiddleIso S).inv ≫ (kernel.ι (sequentialProductDifferenceMap S)).τ₂ =
      sequentialLimitToProduct S.X₂ := by
  simp only [sequentialRoosKernelMiddleIso, Iso.trans_inv, Iso.symm_inv, Category.assoc,
    PreservesKernel.iso_inv_ι, sequentialLimitKernelIso_hom_ι]

@[reassoc]
theorem sequentialRoosKernelRightIso_inv_ι :
    (sequentialRoosKernelRightIso S).inv ≫ (kernel.ι (sequentialProductDifferenceMap S)).τ₃ =
      sequentialLimitToProduct S.X₃ := by
  simp only [sequentialRoosKernelRightIso, Iso.trans_inv, Iso.symm_inv, Category.assoc,
    PreservesKernel.iso_inv_ι, sequentialLimitKernelIso_hom_ι]

@[reassoc]
theorem sequentialRoosKernelLeftIso_hom_toProduct :
    (sequentialRoosKernelLeftIso S).hom ≫ sequentialLimitToProduct S.X₁ =
      (kernel.ι (sequentialProductDifferenceMap S)).τ₁ := by
  apply (cancel_epi (sequentialRoosKernelLeftIso S).inv).1
  rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp, sequentialRoosKernelLeftIso_inv_ι]

@[reassoc]
theorem sequentialRoosKernelMiddleIso_hom_toProduct :
    (sequentialRoosKernelMiddleIso S).hom ≫ sequentialLimitToProduct S.X₂ =
      (kernel.ι (sequentialProductDifferenceMap S)).τ₂ := by
  apply (cancel_epi (sequentialRoosKernelMiddleIso S).inv).1
  rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp, sequentialRoosKernelMiddleIso_inv_ι]

@[reassoc]
theorem sequentialRoosKernelRightIso_hom_toProduct :
    (sequentialRoosKernelRightIso S).hom ≫ sequentialLimitToProduct S.X₃ =
      (kernel.ι (sequentialProductDifferenceMap S)).τ₃ := by
  apply (cancel_epi (sequentialRoosKernelRightIso S).inv).1
  rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp, sequentialRoosKernelRightIso_inv_ι]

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
