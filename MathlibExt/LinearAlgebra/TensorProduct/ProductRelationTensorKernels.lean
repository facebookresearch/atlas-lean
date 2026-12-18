/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.TensorProduct.ProductRelationTensorChart
public import Mathlib.Algebra.Module.Submodule.Equiv

/-!
# Actual tensor quotient product charts compare original coefficient kernels

The original tensor product quotient chart intertwines the actual product
coefficient End with the two actual component tensor Ends. Native submodule
restriction of that chart gives the original coefficient-kernel comparison.
Native product End kernels then retain the original component kernel classes.

This uses existing native ofSubmodule' and ker_prodMap, without a duplicated
kernel-product factory or an expected tensor-kernel comparison premise.

Source: derived here.
-/

@[expose] public noncomputable section

open scoped TensorProduct

universe uR vM vP₀ vP₁ vN₀ vN₁

namespace MathlibExt.ProductRelationCoefficient

open FiniteRelationCoefficient

variable {R : Type uR} [CommRing R]
variable {M : Type vM} [AddCommGroup M] [Module R M]
variable {P₀ : Type vP₀} [AddCommGroup P₀] [Module R P₀]
variable {P₁ : Type vP₁} [AddCommGroup P₁] [Module R P₁]
variable {N₀ : Type vN₀} [AddCommGroup N₀] [Module R N₀]
variable {N₁ : Type vN₁} [AddCommGroup N₁] [Module R N₁]

/-- **The native product-kernel subtype retains the original component kernel elements.**

**Local data.** Fix the existing commutative ring R, R-modules U,V and submodules K_0≤U,K_1≤V.
K_0.prod K_1 is the native product submodule of U×V and the target is the product of the two actual
subtypes.

The actual map sends \(((u,v),(u\in K_0,v\in K_1))\) to \(((u,u\in K_0),(v,v\in K_1))\), with the
same original values.

**Context.** This private representation helper follows native ker_prodMap and changes no original
coefficient object or action.

Source: derived here.
-/
private def kernelProdSubtypeEquiv {U V : Type*} [AddCommGroup U] [AddCommGroup V]
    [Module R U] [Module R V] (K₀ : Submodule R U) (K₁ : Submodule R V) :
    K₀.prod K₁ ≃ₗ[R] K₀ × K₁ where
  toFun q := (⟨q.1.1,q.2.1⟩,⟨q.1.2,q.2.2⟩)
  invFun q := ⟨(q.1,q.2),q.1.property,q.2.property⟩
  left_inv q := Subtype.ext rfl
  right_inv q := by apply Prod.ext <;> apply Subtype.ext <;> rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **The actual tensor product coefficient kernel is the original chart preimage.**

**Local data.** Fix a commutative ring R and R-modules M,P_i,N_i with A_i:P_i→ₗ[R]N_i and
x_i∈relationEndPairs A_i. Put \(J_i=\operatorname{range}(1_M\otimes
(\operatorname{range}A_i).\mathrm{subtype})\), \(J=\operatorname{range}(1_M\otimes
(\operatorname{range}(A_0\times A_1)).\mathrm{subtype})\), \(Q_i=(M\otimes_R N_i)/J_i\) and
\(Q=(M\otimes_R(N_0\times N_1))/J\). Set c_M=productTensorQuotientChart M A_0 A_1,
T_i=tensorRelationEnd M x_i and T=tensorRelationEnd M (productRelationPair x_0 x_1). The kernel
chart c_{K,M} is productTensorKernelChart x_0 x_1.

One has \(\ker T_{x_0\times x_1}=c_M^{-1}(\ker(T_{x_0}\times T_{x_1}))\).

**Context.** The actual original tensor chart action square is proved; its native injectivity
reflects zero of the original coefficient action in both directions.

Source: derived here.
-/
theorem productTensorKernel_comap {A₀ : P₀ →ₗ[R] N₀} {A₁ : P₁ →ₗ[R] N₁}
    (x₀ : relationEndPairs A₀) (x₁ : relationEndPairs A₁) :
    (tensorRelationEnd M (productRelationPair x₀ x₁)).ker =
      ((tensorRelationEnd M x₀).prodMap (tensorRelationEnd M x₁)).ker.comap
        (productTensorQuotientChart M A₀ A₁).toLinearMap := by
  ext q
  change tensorRelationEnd M (productRelationPair x₀ x₁) q = 0 ↔
    ((tensorRelationEnd M x₀).prodMap (tensorRelationEnd M x₁))
      (productTensorQuotientChart M A₀ A₁ q) = 0
  have h := LinearMap.congr_fun (productTensorQuotientChart_action (M := M) x₀ x₁) q
  constructor
  · intro hq
    rw [hq,map_zero] at h
    exact h.symm
  · intro hq
    apply (productTensorQuotientChart M A₀ A₁).injective
    rw [map_zero]
    exact h.trans hq

/-- **The actual tensor product coefficient kernel has its original component chart.**

**Local data.** Fix a commutative ring R and R-modules M,P_i,N_i with A_i:P_i→ₗ[R]N_i and
x_i∈relationEndPairs A_i. Put \(J_i=\operatorname{range}(1_M\otimes
(\operatorname{range}A_i).\mathrm{subtype})\), \(J=\operatorname{range}(1_M\otimes
(\operatorname{range}(A_0\times A_1)).\mathrm{subtype})\), \(Q_i=(M\otimes_R N_i)/J_i\) and
\(Q=(M\otimes_R(N_0\times N_1))/J\). Set c_M=productTensorQuotientChart M A_0 A_1,
T_i=tensorRelationEnd M x_i and T=tensorRelationEnd M (productRelationPair x_0 x_1). The kernel
chart c_{K,M} is productTensorKernelChart x_0 x_1.

The comparison is \(\ker T_{x_0\times x_1}\cong\ker T_{x_0}\times\ker T_{x_1}\).

**Context.** The actual kernel-comap equality just proved, native ofSubmodule' of the original
tensor chart, and native ker_prodMap give the original kernel comparison. No tensor flatness or
desired comparison is assumed.

Source: derived here.
-/
def productTensorKernelChart {A₀ : P₀ →ₗ[R] N₀} {A₁ : P₁ →ₗ[R] N₁}
    (x₀ : relationEndPairs A₀) (x₁ : relationEndPairs A₁) :
    (tensorRelationEnd M (productRelationPair x₀ x₁)).ker ≃ₗ[R]
      (tensorRelationEnd M x₀).ker × (tensorRelationEnd M x₁).ker :=
  LinearEquiv.ofEq _ _ (productTensorKernel_comap (M := M) x₀ x₁) ≪≫ₗ
    (productTensorQuotientChart M A₀ A₁).ofSubmodule'
      ((tensorRelationEnd M x₀).prodMap (tensorRelationEnd M x₁)).ker ≪≫ₗ
    LinearEquiv.ofEq _ _ (LinearMap.ker_prodMap _ _) ≪≫ₗ
    kernelProdSubtypeEquiv (tensorRelationEnd M x₀).ker (tensorRelationEnd M x₁).ker

/-- **The actual tensor kernel chart retains its original first component quotient class.**

**Local data.** Fix a commutative ring R and R-modules M,P_i,N_i with A_i:P_i→ₗ[R]N_i and
x_i∈relationEndPairs A_i. Put \(J_i=\operatorname{range}(1_M\otimes
(\operatorname{range}A_i).\mathrm{subtype})\), \(J=\operatorname{range}(1_M\otimes
(\operatorname{range}(A_0\times A_1)).\mathrm{subtype})\), \(Q_i=(M\otimes_R N_i)/J_i\) and
\(Q=(M\otimes_R(N_0\times N_1))/J\). Set c_M=productTensorQuotientChart M A_0 A_1,
T_i=tensorRelationEnd M x_i and T=tensorRelationEnd M (productRelationPair x_0 x_1). The kernel
chart c_{K,M} is productTensorKernelChart x_0 x_1. Fix \(q\in\ker T\), whose underlying class lies
in \(Q\).

One has \(c_{K,M}(q)_0=c_M(q)_0\) on underlying original quotient values.

**Context.** Native ofEq/ofSubmodule' and the product kernel subtype retain the original actual
tensor chart value without changing its coefficient kernel equation.

Source: derived here.
-/
@[simp] theorem productTensorKernelChart_fst {A₀ : P₀ →ₗ[R] N₀} {A₁ : P₁ →ₗ[R] N₁}
    (x₀ : relationEndPairs A₀) (x₁ : relationEndPairs A₁)
    (q : (tensorRelationEnd M (productRelationPair x₀ x₁)).ker) :
    ((productTensorKernelChart (M := M) x₀ x₁ q).1 :
      (M ⊗[R] N₀) ⧸ TensorCoefficientQuotient.coefficientRange M (LinearMap.range A₀)) =
      (productTensorQuotientChart M A₀ A₁ q).1 := rfl

/-- **The actual tensor kernel chart retains its original second component quotient class.**

**Local data.** Fix a commutative ring R and R-modules M,P_i,N_i with A_i:P_i→ₗ[R]N_i and
x_i∈relationEndPairs A_i. Put \(J_i=\operatorname{range}(1_M\otimes
(\operatorname{range}A_i).\mathrm{subtype})\), \(J=\operatorname{range}(1_M\otimes
(\operatorname{range}(A_0\times A_1)).\mathrm{subtype})\), \(Q_i=(M\otimes_R N_i)/J_i\) and
\(Q=(M\otimes_R(N_0\times N_1))/J\). Set c_M=productTensorQuotientChart M A_0 A_1,
T_i=tensorRelationEnd M x_i and T=tensorRelationEnd M (productRelationPair x_0 x_1). The kernel
chart c_{K,M} is productTensorKernelChart x_0 x_1. Fix \(q\in\ker T\), whose underlying class lies
in \(Q\).

One has \(c_{K,M}(q)_1=c_M(q)_1\) on the underlying original quotient values.

Source: derived here.
-/
@[simp] theorem productTensorKernelChart_snd {A₀ : P₀ →ₗ[R] N₀} {A₁ : P₁ →ₗ[R] N₁}
    (x₀ : relationEndPairs A₀) (x₁ : relationEndPairs A₁)
    (q : (tensorRelationEnd M (productRelationPair x₀ x₁)).ker) :
    ((productTensorKernelChart (M := M) x₀ x₁ q).2 :
      (M ⊗[R] N₁) ⧸ TensorCoefficientQuotient.coefficientRange M (LinearMap.range A₁)) =
      (productTensorQuotientChart M A₀ A₁ q).2 := rfl

/-- **The actual tensor product coefficient kernel chart retains original power layers.**

**Local data.** Fix a commutative ring R and R-modules M,P_i,N_i with A_i:P_i→ₗ[R]N_i and
x_i∈relationEndPairs A_i. Put \(J_i=\operatorname{range}(1_M\otimes
(\operatorname{range}A_i).\mathrm{subtype})\), \(J=\operatorname{range}(1_M\otimes
(\operatorname{range}(A_0\times A_1)).\mathrm{subtype})\), \(Q_i=(M\otimes_R N_i)/J_i\) and
\(Q=(M\otimes_R(N_0\times N_1))/J\). Set c_M=productTensorQuotientChart M A_0 A_1,
T_i=tensorRelationEnd M x_i and T=tensorRelationEnd M (productRelationPair x_0 x_1). The kernel
chart c_{K,M} is productTensorKernelChart x_0 x_1. Fix k∈ℕ; every displayed power is the ordinary
k-th End power from the actual statement.

One has \(\ker T_{x_0\times x_1}^{k}\cong\ker T_{x_0}^{k}\times\ker T_{x_1}^{k}\).

**Context.** The native product relation-pair and actual tensor action ring power laws retain the
original kernel models. The earned chart is applied to those original powers.

Source: derived here.
-/
def productTensorPowerKernelChart {A₀ : P₀ →ₗ[R] N₀} {A₁ : P₁ →ₗ[R] N₁}
    (x₀ : relationEndPairs A₀) (x₁ : relationEndPairs A₁) (k : ℕ) :
    ((tensorRelationEnd M (productRelationPair x₀ x₁)) ^ k).ker ≃ₗ[R]
      ((tensorRelationEnd M x₀) ^ k).ker × ((tensorRelationEnd M x₁) ^ k).ker := by
  simpa only [productRelationPair_pow,tensorRelationEnd_pow] using
    productTensorKernelChart (M := M) (x₀ ^ k) (x₁ ^ k)

end MathlibExt.ProductRelationCoefficient
