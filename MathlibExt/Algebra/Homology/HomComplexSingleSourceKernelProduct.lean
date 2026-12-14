/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplexSingleSourceProduct
public import MathlibExt.Algebra.Homology.HomComplexSingleSourceKernel
public import MathlibExt.Algebra.Homology.HomComplexKernelProductNaturality

/-!
# Original kernel-product readers in regular single-source coordinates

The native tensor-unit coproduct turns the existing tensor product of two
homogeneous kernel cochains into a cochain from the regular single source.
Reading its original kernel inclusion gives the original ambient term
product. For two actual lifts the same reader uses the original ambient
cochains, with no separately constructed multiplication or point model.

An actual multiplication-preserving coefficient square transports this
same product by the native kernel map. The construction needs no monoid
or unit structure on the kernel and no closed-cochain condition.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits MonoidalCategory HomologicalComplex
open scoped TensorProduct

namespace CochainComplex.HomComplex.Cochain

universe u

variable (R : Type u) [CommRing R]
  [∀ (X Y : GradedObject ℤ (ModuleCat.{u} R)), GradedObject.HasTensor X Y]
  [∀ (X : ModuleCat.{u} R), PreservesColimit (Functor.empty.{0} (ModuleCat.{u} R))
    ((curriedTensor (ModuleCat.{u} R)).obj X)]
  [∀ (X : ModuleCat.{u} R), PreservesColimit (Functor.empty.{0} (ModuleCat.{u} R))
    ((curriedTensor (ModuleCat.{u} R)).flip.obj X)]
  [∀ (W X Y Z : GradedObject ℤ (ModuleCat.{u} R)), GradedObject.HasTensor₄ObjExt W X Y Z]
  [∀ (X Y Z : GradedObject ℤ (ModuleCat.{u} R)), GradedObject.HasGoodTensor₁₂Tensor X Y Z]
  [∀ (X Y Z : GradedObject ℤ (ModuleCat.{u} R)), GradedObject.HasGoodTensorTensor₂₃ X Y Z]

local notation "U₀" => (HomologicalComplex.single (ModuleCat.{u} R) (.up ℤ) 0).obj
  (ModuleCat.of R R)

variable {A B : CochainComplex (ModuleCat.{u} R) ℤ} {m n : ℤ}

local instance cochainMonoidalPreadditive :
    MonoidalPreadditive (CochainComplex (ModuleCat.{u} R) ℤ) :=
  CochainComplex.moduleCochainMonoidalPreadditive (R := R)

/-- The original inclusion reader of the raw kernel product is the
original ambient product of the two post-inclusion coordinates. -/
theorem singleSourceTermLinearEquiv_kernelProduct_ι
    (μA : A ⊗ A ⟶ A) (μB : B ⊗ B ⟶ B)
    (ε : A ⟶ B) (hε : μA ≫ ε = (ε ⊗ₘ ε) ≫ μB)
    (f : Cochain U₀ (kernel ε) m) (g : Cochain U₀ (kernel ε) n) :
    singleSourceTermLinearEquiv R A (m + n)
        ((((ofHom ((λ_ U₀).inv)).comp (tensor f g) (zero_add (m + n))).comp
            (ofHom (CategoryTheory.MonoidalCategory.kernelMulOf μA μB ε hε))
            (add_zero (m + n))).comp (ofHom (kernel.ι ε)) (add_zero (m + n))) =
      (μA.f (m + n)).hom ((ιTensorObj A A m n (m + n) rfl).hom
        (singleSourceTermLinearEquiv R A m
            (f.comp (ofHom (kernel.ι ε)) (add_zero m)) ⊗ₜ[R]
          singleSourceTermLinearEquiv R A n
            (g.comp (ofHom (kernel.ι ε)) (add_zero n)))) := by
  have hp := congrArg
    (fun z : Cochain (U₀ ⊗ U₀) A (m + n) =>
      (ofHom ((λ_ U₀).inv)).comp z (zero_add (m + n)))
    (tensor_kernelMulOf_comp_ι μA μB ε hε f g)
  have hp' :
      (((ofHom ((λ_ U₀).inv)).comp (tensor f g) (zero_add (m + n))).comp
          (ofHom (CategoryTheory.MonoidalCategory.kernelMulOf μA μB ε hε))
          (add_zero (m + n))).comp (ofHom (kernel.ι ε)) (add_zero (m + n)) =
        ((ofHom ((λ_ U₀).inv)).comp
          (tensor (f.comp (ofHom (kernel.ι ε)) (add_zero m))
            (g.comp (ofHom (kernel.ι ε)) (add_zero n))) (zero_add (m + n))).comp
          (ofHom μA) (add_zero (m + n)) := by
    simpa only [comp_assoc_of_first_is_zero_cochain] using hp
  rw [hp', singleSourceTermLinearEquiv_unitProduct]

/-- Two actual native lifts retain their original ambient coordinates
under the same kernel-product reader. The annihilation proofs are unchanged. -/
theorem singleSourceTermLinearEquiv_liftKernelProduct_ι
    (μA : A ⊗ A ⟶ A) (μB : B ⊗ B ⟶ B)
    (ε : A ⟶ B) (hε : μA ≫ ε = (ε ⊗ₘ ε) ≫ μB)
    (f : Cochain U₀ A m) (g : Cochain U₀ A n)
    (hf : f.comp (ofHom ε) (add_zero m) = 0)
    (hg : g.comp (ofHom ε) (add_zero n) = 0) :
    singleSourceTermLinearEquiv R A (m + n)
        ((((ofHom ((λ_ U₀).inv)).comp
            (tensor (liftKernel ε f hf) (liftKernel ε g hg)) (zero_add (m + n))).comp
            (ofHom (CategoryTheory.MonoidalCategory.kernelMulOf μA μB ε hε))
            (add_zero (m + n))).comp (ofHom (kernel.ι ε)) (add_zero (m + n))) =
      (μA.f (m + n)).hom ((ιTensorObj A A m n (m + n) rfl).hom
        (singleSourceTermLinearEquiv R A m f ⊗ₜ[R]
          singleSourceTermLinearEquiv R A n g)) := by
  rw [singleSourceTermLinearEquiv_kernelProduct_ι, liftKernel_comp_ι, liftKernel_comp_ι]

variable {A₁ A₂ B₁ B₂ : CochainComplex (ModuleCat.{u} R) ℤ}

/-- The original unit-source product is carried by the same native
coefficient-kernel map when the actual square preserves multiplication. -/
theorem singleSourceTermLinearEquiv_kernelProduct_kernelMap
    (μA₁ : A₁ ⊗ A₁ ⟶ A₁) (μB₁ : B₁ ⊗ B₁ ⟶ B₁)
    (μA₂ : A₂ ⊗ A₂ ⟶ A₂) (μB₂ : B₂ ⊗ B₂ ⟶ B₂)
    (ε₁ : A₁ ⟶ B₁) (ε₂ : A₂ ⟶ B₂)
    (hε₁ : μA₁ ≫ ε₁ = (ε₁ ⊗ₘ ε₁) ≫ μB₁)
    (hε₂ : μA₂ ≫ ε₂ = (ε₂ ⊗ₘ ε₂) ≫ μB₂)
    (α : A₁ ⟶ A₂) (β : B₁ ⟶ B₂) (h : ε₁ ≫ β = α ≫ ε₂)
    (hα : μA₁ ≫ α = (α ⊗ₘ α) ≫ μA₂)
    (f : Cochain U₀ (kernel ε₁) m) (g : Cochain U₀ (kernel ε₁) n) :
    singleSourceTermLinearEquiv R (kernel ε₂) (m + n)
        ((((ofHom ((λ_ U₀).inv)).comp (tensor f g) (zero_add (m + n))).comp
            (ofHom (CategoryTheory.MonoidalCategory.kernelMulOf μA₁ μB₁ ε₁ hε₁))
            (add_zero (m + n))).comp (ofHom (kernel.map ε₁ ε₂ α β h)) (add_zero _)) =
      singleSourceTermLinearEquiv R (kernel ε₂) (m + n)
        (((ofHom ((λ_ U₀).inv)).comp
            (tensor (f.comp (ofHom (kernel.map ε₁ ε₂ α β h)) (add_zero m))
              (g.comp (ofHom (kernel.map ε₁ ε₂ α β h)) (add_zero n)))
            (zero_add (m + n))).comp
              (ofHom (CategoryTheory.MonoidalCategory.kernelMulOf μA₂ μB₂ ε₂ hε₂))
              (add_zero (m + n))) := by
  have hp := congrArg
    (fun z : Cochain (U₀ ⊗ U₀) (kernel ε₂) (m + n) =>
      (ofHom ((λ_ U₀).inv)).comp z (zero_add (m + n)))
    (tensor_kernelMulOf_comp_kernelMap μA₁ μB₁ μA₂ μB₂
      ε₁ ε₂ hε₁ hε₂ α β h hα f g)
  apply congrArg (singleSourceTermLinearEquiv R (kernel ε₂) (m + n))
  simpa only [comp_assoc_of_first_is_zero_cochain] using hp

end CochainComplex.HomComplex.Cochain
