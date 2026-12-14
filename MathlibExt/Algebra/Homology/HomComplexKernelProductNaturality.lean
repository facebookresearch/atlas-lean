/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.KernelMultiplicationOfMaps
public import MathlibExt.Algebra.Homology.HomComplexKernelNaturality
public import MathlibExt.Algebra.Homology.TwistingAugmentationKernel
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic

/-!
# Coefficient maps of products of homogeneous kernel lifts

Two original homogeneous cochains annihilated by an augmentation are lifted
through its native kernel. Tensoring their lifts and following the specified
raw kernel product retains the ambient product after the original inclusion.

An actual coefficient square preserving the ambient multiplication carries
this product to the product of the two mapped lifts. The map is the same
native kernel.map used for both multiplication and homogeneous lifting.
No monoid or unit structure is put on either kernel, and no scalar-extension
functor, cocycle equation, flatness, or expected comparison is an input.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits MonoidalCategory HomologicalComplex

namespace CochainComplex.HomComplex.Cochain

variable {R : Type*} [CommRing R]
  [∀ (X Y : GradedObject ℤ (ModuleCat R)), GradedObject.HasTensor X Y]
  [∀ (X : ModuleCat R), PreservesColimit (Functor.empty.{0} (ModuleCat R))
    ((curriedTensor (ModuleCat R)).obj X)]
  [∀ (X : ModuleCat R), PreservesColimit (Functor.empty.{0} (ModuleCat R))
    ((curriedTensor (ModuleCat R)).flip.obj X)]
  [∀ (W X Y Z : GradedObject ℤ (ModuleCat R)), GradedObject.HasTensor₄ObjExt W X Y Z]
  [∀ (X Y Z : GradedObject ℤ (ModuleCat R)), GradedObject.HasGoodTensor₁₂Tensor X Y Z]
  [∀ (X Y Z : GradedObject ℤ (ModuleCat R)), GradedObject.HasGoodTensorTensor₂₃ X Y Z]
  {P Q A B A₁ B₁ A₂ B₂ : CochainComplex (ModuleCat R) ℤ} {m n : ℤ}

local instance cochainMonoidalPreadditive :
    MonoidalPreadditive (CochainComplex (ModuleCat R) ℤ) :=
  CochainComplex.moduleCochainMonoidalPreadditive (R := R)

/-- The raw homogeneous kernel product keeps the original ambient product. -/
theorem tensor_kernelMulOf_comp_ι (μA : A ⊗ A ⟶ A) (μB : B ⊗ B ⟶ B)
    (ε : A ⟶ B) (hε : μA ≫ ε = (ε ⊗ₘ ε) ≫ μB)
    (f : Cochain P (kernel ε) m) (g : Cochain Q (kernel ε) n) :
    ((tensor f g).comp
        (ofHom (CategoryTheory.MonoidalCategory.kernelMulOf μA μB ε hε))
        (add_zero (m + n))).comp (ofHom (kernel.ι ε)) (add_zero (m + n)) =
      (tensor (f.comp (ofHom (kernel.ι ε)) (add_zero m))
        (g.comp (ofHom (kernel.ι ε)) (add_zero n))).comp (ofHom μA) (add_zero (m + n)) := by
  have hμ := congrArg ofHom
    (CategoryTheory.MonoidalCategory.kernelMulOf_ι μA μB ε hε)
  rw [ofHom_comp, ofHom_comp] at hμ
  rw [comp_assoc_of_second_is_zero_cochain, hμ,
    ← comp_assoc_of_second_is_zero_cochain, tensor_comp_ofHom_tensorHom]

/-- In particular, the product of two actual kernel lifts has the original inclusion. -/
theorem tensor_liftKernel_mulOf_comp_ι (μA : A ⊗ A ⟶ A) (μB : B ⊗ B ⟶ B)
    (ε : A ⟶ B) (hε : μA ≫ ε = (ε ⊗ₘ ε) ≫ μB)
    (f : Cochain P A m) (g : Cochain Q A n)
    (hf : f.comp (ofHom ε) (add_zero m) = 0)
    (hg : g.comp (ofHom ε) (add_zero n) = 0) :
    ((tensor (liftKernel ε f hf) (liftKernel ε g hg)).comp
        (ofHom (CategoryTheory.MonoidalCategory.kernelMulOf μA μB ε hε))
        (add_zero (m + n))).comp (ofHom (kernel.ι ε)) (add_zero (m + n)) =
      (tensor f g).comp (ofHom μA) (add_zero (m + n)) := by
  rw [tensor_kernelMulOf_comp_ι, liftKernel_comp_ι, liftKernel_comp_ι]

section CoefficientSquare

variable (μA₁ : A₁ ⊗ A₁ ⟶ A₁) (μB₁ : B₁ ⊗ B₁ ⟶ B₁)
  (μA₂ : A₂ ⊗ A₂ ⟶ A₂) (μB₂ : B₂ ⊗ B₂ ⟶ B₂)
  (ε₁ : A₁ ⟶ B₁) (ε₂ : A₂ ⟶ B₂)
  (hε₁ : μA₁ ≫ ε₁ = (ε₁ ⊗ₘ ε₁) ≫ μB₁)
  (hε₂ : μA₂ ≫ ε₂ = (ε₂ ⊗ₘ ε₂) ≫ μB₂)
  (α : A₁ ⟶ A₂) (β : B₁ ⟶ B₂) (h : ε₁ ≫ β = α ≫ ε₂)
  (hα : μA₁ ≫ α = (α ⊗ₘ α) ≫ μA₂)

include hα

/-- The same native coefficient-kernel map preserves products in every pair of degrees. -/
theorem tensor_kernelMulOf_comp_kernelMap
    (f : Cochain P (kernel ε₁) m) (g : Cochain Q (kernel ε₁) n) :
    ((tensor f g).comp
        (ofHom (CategoryTheory.MonoidalCategory.kernelMulOf μA₁ μB₁ ε₁ hε₁))
        (add_zero (m + n))).comp (ofHom (kernel.map ε₁ ε₂ α β h))
          (add_zero (m + n)) =
      (tensor (f.comp (ofHom (kernel.map ε₁ ε₂ α β h)) (add_zero m))
        (g.comp (ofHom (kernel.map ε₁ ε₂ α β h)) (add_zero n))).comp
          (ofHom (CategoryTheory.MonoidalCategory.kernelMulOf μA₂ μB₂ ε₂ hε₂))
          (add_zero (m + n)) := by
  have hμ := congrArg ofHom
    (CategoryTheory.MonoidalCategory.kernelMulOf_map μA₁ μB₁ μA₂ μB₂
      ε₁ ε₂ hε₁ hε₂ α β h hα)
  rw [ofHom_comp, ofHom_comp] at hμ
  rw [comp_assoc_of_second_is_zero_cochain, hμ,
    ← comp_assoc_of_second_is_zero_cochain, tensor_comp_ofHom_tensorHom]

/-- A single coefficient map carries the product of the original two lifts to
the product of the mapped lifts. Both mapped annihilations are earned from the square. -/
theorem tensor_liftKernel_mulOf_comp_kernelMap
    (f : Cochain P A₁ m) (g : Cochain Q A₁ n)
    (hf : f.comp (ofHom ε₁) (add_zero m) = 0)
    (hg : g.comp (ofHom ε₁) (add_zero n) = 0) :
    ((tensor (liftKernel ε₁ f hf) (liftKernel ε₁ g hg)).comp
        (ofHom (CategoryTheory.MonoidalCategory.kernelMulOf μA₁ μB₁ ε₁ hε₁))
        (add_zero (m + n))).comp (ofHom (kernel.map ε₁ ε₂ α β h))
          (add_zero (m + n)) =
      (tensor
        (liftKernel ε₂ (f.comp (ofHom α) (add_zero m)) (by
          rw [comp_assoc_of_second_is_zero_cochain, ← ofHom_comp, ← h, ofHom_comp,
            ← comp_assoc_of_second_is_zero_cochain, hf, Cochain.zero_comp]))
        (liftKernel ε₂ (g.comp (ofHom α) (add_zero n)) (by
          rw [comp_assoc_of_second_is_zero_cochain, ← ofHom_comp, ← h, ofHom_comp,
            ← comp_assoc_of_second_is_zero_cochain, hg, Cochain.zero_comp]))).comp
        (ofHom (CategoryTheory.MonoidalCategory.kernelMulOf μA₂ μB₂ ε₂ hε₂))
        (add_zero (m + n)) := by
  rw [tensor_kernelMulOf_comp_kernelMap (hα := hα), liftKernel_naturality, liftKernel_naturality]

end CoefficientSquare

end CochainComplex.HomComplex.Cochain
