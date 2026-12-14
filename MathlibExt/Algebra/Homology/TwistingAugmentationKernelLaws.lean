/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.TwistingAugmentationKernel
public import MathlibExt.Algebra.Homology.TensorCochainCoherence

/-!
# Associativity and the signed differential in an augmentation kernel

The induced kernel multiplication is associative because its original inclusion is monic
and intertwines it with the multiplication of A. The kernel convolution satisfies the same
signed Leibniz law as the original convolution. Its two right-hand terms use the original
coproduct and induced multiplication with explicit transports to degree m+n+1.

These laws use the multiplication and native Hom differential already given on A; the
coefficient kernel receives no unit or MonObj instance. The canonical homogeneous kernel
lift and its existing naturality are retained unchanged.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory HomologicalComplex

namespace CochainComplex

variable {R : Type*} [CommRing R]
variable {C A : CochainComplex (ModuleCat R) ℤ}
variable [∀ (X Y : GradedObject ℤ (ModuleCat R)), GradedObject.HasTensor X Y]
variable [∀ (X : ModuleCat R), PreservesColimit (Functor.empty.{0} (ModuleCat R))
  ((curriedTensor (ModuleCat R)).obj X)]
variable [∀ (X : ModuleCat R), PreservesColimit (Functor.empty.{0} (ModuleCat R))
  ((curriedTensor (ModuleCat R)).flip.obj X)]
variable [∀ (W X Y Z : GradedObject ℤ (ModuleCat R)), GradedObject.HasTensor₄ObjExt W X Y Z]
variable [∀ (X Y Z : GradedObject ℤ (ModuleCat R)), GradedObject.HasGoodTensor₁₂Tensor X Y Z]
variable [∀ (X Y Z : GradedObject ℤ (ModuleCat R)), GradedObject.HasGoodTensorTensor₂₃ X Y Z]
variable [MonObj A] [ComonObj C]

/-- The induced nonunital multiplication on the actual augmentation kernel is associative.
The native ambient multiplication law descends through its original monic inclusion. -/
theorem augmentationKernelMul_assoc
    (ε : A ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ)) [IsMonHom ε] :
    (augmentationKernelMul ε ▷ kernel ε) ≫ augmentationKernelMul ε =
      (α_ (kernel ε) (kernel ε) (kernel ε)).hom ≫
        (kernel ε ◁ augmentationKernelMul ε) ≫ augmentationKernelMul ε := by
  apply (cancel_mono (kernel.ι ε)).1
  have h := congrArg
    (fun f : (A ⊗ A) ⊗ A ⟶ A =>
      (((kernel.ι ε) ⊗ₘ (kernel.ι ε)) ⊗ₘ (kernel.ι ε)) ≫ f)
    (MonObj.mul_assoc A)
  simpa only [Category.assoc, ← MonoidalCategory.id_tensorHom,
    ← MonoidalCategory.tensorHom_id, augmentationKernelMul_ι,
    MonoidalCategory.tensorHom_comp_tensorHom,
    MonoidalCategory.tensorHom_comp_tensorHom_assoc,
    MonoidalCategory.associator_naturality_assoc, Category.id_comp, Category.comp_id] using h

private theorem augmentationKernelProduct_degree_comp_ι
    (ε : A ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ)) [IsMonHom ε]
    {m n t : ℤ} (h : m + n = t) (f : HomComplex.Cochain C (kernel ε) m)
    (g : HomComplex.Cochain C (kernel ε) n) :
    ((((HomComplex.Cochain.ofHom (ComonObj.comul (X := C))).comp
        (HomComplex.Cochain.tensor f g) (by lia : (0 : ℤ) + (m + n) = t)).comp
        (HomComplex.Cochain.ofHom (augmentationKernelMul ε)) (add_zero t)).comp
        (HomComplex.Cochain.ofHom (kernel.ι ε)) (add_zero t) =
      ((HomComplex.Cochain.ofHom (ComonObj.comul (X := C))).comp
        (HomComplex.Cochain.tensor
          (f.comp (HomComplex.Cochain.ofHom (kernel.ι ε)) (add_zero m))
          (g.comp (HomComplex.Cochain.ofHom (kernel.ι ε)) (add_zero n)))
        (by lia : (0 : ℤ) + (m + n) = t)).comp
        (HomComplex.Cochain.ofHom (MonObj.mul (X := A))) (add_zero t) := by
  subst t
  exact augmentationKernelConv_comp_ι ε f g

/-- Kernel convolution satisfies the original signed Leibniz law in every pair of integer
degrees. Both terms are identified in degree m+n+1 using their literal tensor composites,
so the sign is m.negOnePow and no unital algebra structure is required on the kernel. -/
theorem augmentationKernelConv_leibniz
    (ε : A ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ)) [IsMonHom ε]
    {m n : ℤ} (f : HomComplex.Cochain C (kernel ε) m)
    (g : HomComplex.Cochain C (kernel ε) n) :
    HomComplex.δ (m + n) (m + n + 1) (augmentationKernelConv ε f g) =
      (((HomComplex.Cochain.ofHom (ComonObj.comul (X := C))).comp
        (HomComplex.Cochain.tensor (HomComplex.δ m (m + 1) f) g)
        (by lia : (0 : ℤ) + (m + 1 + n) = m + n + 1)).comp
        (HomComplex.Cochain.ofHom (augmentationKernelMul ε)) (add_zero (m + n + 1))) +
      m.negOnePow • ((((HomComplex.Cochain.ofHom (ComonObj.comul (X := C))).comp
        (HomComplex.Cochain.tensor f (HomComplex.δ n (n + 1) g))
        (by lia : (0 : ℤ) + (m + (n + 1)) = m + n + 1)).comp
        (HomComplex.Cochain.ofHom (augmentationKernelMul ε)) (add_zero (m + n + 1))) := by
  unfold augmentationKernelConv
  rw [HomComplex.δ_comp (n₁ := m + n) (n₂ := 0) (n₁₂ := m + n) _ _
    (add_zero (m + n)) (m + n + 1) 1 (m + n + 1) rfl rfl (zero_add 1)]
  simp only [HomComplex.δ_ofHom, HomComplex.Cochain.comp_zero, zero_add,
    Int.negOnePow_zero, one_smul]
  rw [HomComplex.δ_comp (n₁ := 0) (n₂ := m + n) (n₁₂ := m + n) _ _
    (zero_add (m + n)) 1 (m + n + 1) (m + n + 1) rfl (zero_add 1) rfl]
  simp only [HomComplex.δ_ofHom, HomComplex.Cochain.zero_comp, smul_zero,
    add_zero]
  apply HomComplex.Cochain.ext
  intro r s hrs
  rw [HomComplex.Cochain.comp_v _ _ _ r s s (by omega) (add_zero s),
    HomComplex.Cochain.comp_v _ _ _ r r s (add_zero r) hrs]
  rw [HomComplex.Cochain.tensor_δ_v f g r s hrs]
  simp only [HomComplex.Cochain.add_v, HomComplex.Cochain.units_smul_v]
  rw [HomComplex.Cochain.comp_v _ _ _ r s s (by omega) (add_zero s),
    HomComplex.Cochain.comp_v _ _ _ r r s (add_zero r) (by omega),
    HomComplex.Cochain.comp_v _ _ _ r s s (by omega) (add_zero s),
    HomComplex.Cochain.comp_v _ _ _ r r s (add_zero r) (by omega)]
  simp only [HomComplex.Cochain.tensor_v, HomComplex.Cochain.ofHom_v,
    Preadditive.comp_add, Preadditive.add_comp,
    Linear.comp_units_smul, Linear.units_smul_comp]

end CochainComplex
