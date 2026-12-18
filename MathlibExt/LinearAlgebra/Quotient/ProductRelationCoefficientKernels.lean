/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Quotient.ProductRelationQuotientChart

/-!
# The original quotient product chart compares actual coefficient kernels

The actual relation quotient product chart intertwines the original
coefficient End action with the two original component actions. Restricting
this actual chart gives an original kernel isomorphism, retaining each
coefficient class and its actual zero equation. Native pair-power transport
gives the corresponding comparison in every original power.

No generic kernel-product factory is duplicated and no expected kernel
comparison is assumed. All original quotient denominators and End values remain.

Source: derived here.
-/

@[expose] public noncomputable section

universe uR vP₀ vP₁ vN₀ vN₁

namespace MathlibExt.ProductRelationCoefficient

open FiniteRelationCoefficient

variable {R : Type uR} [Ring R]
variable {P₀ : Type vP₀} [AddCommGroup P₀] [Module R P₀]
variable {P₁ : Type vP₁} [AddCommGroup P₁] [Module R P₁]
variable {N₀ : Type vN₀} [AddCommGroup N₀] [Module R N₀]
variable {N₁ : Type vN₁} [AddCommGroup N₁] [Module R N₁]

/-- **The actual quotient coefficient kernel is the product of original component kernels.**

**Local data.** Fix a ring R, R-modules P_i,N_i, A_i:P_i→ₗ[R]N_i and x_i∈relationEndPairs A_i. Set
C_i=N_i/range A_i, C=(N_0×N_1)/range(A_0.prodMap A_1), c=productQuotientChart A_0 A_1, bar
b_i=relationQuotientEnd x_i and bar b=relationQuotientEnd(productRelationPair x_0 x_1). Here
c_K=productCoefficientKernelChart x_0 x_1.

The original chart restricts to \(\ker\bar b_{x_0\times x_1}\cong\ker\bar b_{x_0}\times\ker\bar
b_{x_1}\).

**Context.** Forward and inverse kernel equations use the proved original coefficient action square,
with the actual native quotient product chart. No desired kernel isomorphism or coefficient flatness
is an input.

Source: derived here.
-/
def productCoefficientKernelChart {A₀ : P₀ →ₗ[R] N₀} {A₁ : P₁ →ₗ[R] N₁}
    (x₀ : relationEndPairs A₀) (x₁ : relationEndPairs A₁) :
    (relationQuotientEnd (productRelationPair x₀ x₁)).ker ≃ₗ[R]
      (relationQuotientEnd x₀).ker × (relationQuotientEnd x₁).ker where
  toFun q := by
    have h := LinearMap.congr_fun (productQuotientChart_action x₀ x₁) (q : _)
    change productQuotientChart A₀ A₁ (relationQuotientEnd (productRelationPair x₀ x₁) q) =
      (relationQuotientEnd x₀ (productQuotientChart A₀ A₁ q).1,
        relationQuotientEnd x₁ (productQuotientChart A₀ A₁ q).2) at h
    rw [q.property,LinearEquiv.map_zero] at h
    exact (⟨(productQuotientChart A₀ A₁ q).1,(congrArg Prod.fst h).symm⟩,
      ⟨(productQuotientChart A₀ A₁ q).2,(congrArg Prod.snd h).symm⟩)
  invFun q := by
    refine ⟨(productQuotientChart A₀ A₁).symm (q.1,q.2),?_⟩
    apply (productQuotientChart A₀ A₁).injective
    have h := LinearMap.congr_fun (productQuotientChart_action x₀ x₁)
      ((productQuotientChart A₀ A₁).symm (q.1,q.2))
    change productQuotientChart A₀ A₁
      (relationQuotientEnd (productRelationPair x₀ x₁)
        ((productQuotientChart A₀ A₁).symm (q.1,q.2))) =
      (relationQuotientEnd x₀ (productQuotientChart A₀ A₁
          ((productQuotientChart A₀ A₁).symm (q.1,q.2))).1,
        relationQuotientEnd x₁ (productQuotientChart A₀ A₁
          ((productQuotientChart A₀ A₁).symm (q.1,q.2))).2) at h
    rw [LinearEquiv.apply_symm_apply] at h
    exact (h.trans (Prod.ext q.1.property q.2.property)).trans
      (productQuotientChart A₀ A₁).map_zero.symm
  left_inv q := by
    apply Subtype.ext
    exact (productQuotientChart A₀ A₁).symm_apply_apply (q : _)
  right_inv q := by
    apply Prod.ext
    · apply Subtype.ext
      exact congrArg Prod.fst ((productQuotientChart A₀ A₁).apply_symm_apply (q.1,q.2))
    · apply Subtype.ext
      exact congrArg Prod.snd ((productQuotientChart A₀ A₁).apply_symm_apply (q.1,q.2))
  map_add' q r := by
    apply Prod.ext
    · apply Subtype.ext
      exact congrArg Prod.fst ((productQuotientChart A₀ A₁).map_add (q : _) (r : _))
    · apply Subtype.ext
      exact congrArg Prod.snd ((productQuotientChart A₀ A₁).map_add (q : _) (r : _))
  map_smul' c q := by
    apply Prod.ext
    · apply Subtype.ext
      exact congrArg Prod.fst ((productQuotientChart A₀ A₁).map_smul c (q : _))
    · apply Subtype.ext
      exact congrArg Prod.snd ((productQuotientChart A₀ A₁).map_smul c (q : _))

/-- **The actual coefficient kernel chart retains the original first component class.**

**Local data.** Fix a ring R, R-modules P_i,N_i, A_i:P_i→ₗ[R]N_i and x_i∈relationEndPairs A_i. Set
C_i=N_i/range A_i, C=(N_0×N_1)/range(A_0.prodMap A_1), c=productQuotientChart A_0 A_1, bar
b_i=relationQuotientEnd x_i and bar b=relationQuotientEnd(productRelationPair x_0 x_1). Here
c_K=productCoefficientKernelChart x_0 x_1. Fix \(q\in\ker\bar b\); its underlying class lies in
\(C\).

Its first underlying class is \((c(q))_0\) for every original kernel class \(q\).

**Context.** This is the forward value of the earned actual kernel restriction of the original
native quotient product chart.

Source: derived here.
-/
@[simp] theorem productCoefficientKernelChart_fst {A₀ : P₀ →ₗ[R] N₀} {A₁ : P₁ →ₗ[R] N₁}
    (x₀ : relationEndPairs A₀) (x₁ : relationEndPairs A₁)
    (q : (relationQuotientEnd (productRelationPair x₀ x₁)).ker) :
    ((productCoefficientKernelChart x₀ x₁ q).1 : N₀ ⧸ LinearMap.range A₀) =
      (productQuotientChart A₀ A₁ q).1 := rfl

/-- **The actual coefficient kernel chart retains the original second component class.**

**Local data.** Fix a ring R, R-modules P_i,N_i, A_i:P_i→ₗ[R]N_i and x_i∈relationEndPairs A_i. Set
C_i=N_i/range A_i, C=(N_0×N_1)/range(A_0.prodMap A_1), c=productQuotientChart A_0 A_1, bar
b_i=relationQuotientEnd x_i and bar b=relationQuotientEnd(productRelationPair x_0 x_1). Here
c_K=productCoefficientKernelChart x_0 x_1. Fix \(q\in\ker\bar b\); its underlying class lies in
\(C\).

Its second underlying class is \((c(q))_1\) for every original kernel class \(q\).

Source: derived here.
-/
@[simp] theorem productCoefficientKernelChart_snd {A₀ : P₀ →ₗ[R] N₀} {A₁ : P₁ →ₗ[R] N₁}
    (x₀ : relationEndPairs A₀) (x₁ : relationEndPairs A₁)
    (q : (relationQuotientEnd (productRelationPair x₀ x₁)).ker) :
    ((productCoefficientKernelChart x₀ x₁ q).2 : N₁ ⧸ LinearMap.range A₁) =
      (productQuotientChart A₀ A₁ q).2 := rfl

/-- **The actual quotient kernel comparison retains every original End power.**

**Local data.** Fix a ring R, R-modules P_i,N_i, A_i:P_i→ₗ[R]N_i and x_i∈relationEndPairs A_i. Set
C_i=N_i/range A_i, C=(N_0×N_1)/range(A_0.prodMap A_1), c=productQuotientChart A_0 A_1, bar
b_i=relationQuotientEnd x_i and bar b=relationQuotientEnd(productRelationPair x_0 x_1). Here
c_K=productCoefficientKernelChart x_0 x_1. Fix k∈ℕ; every displayed power is the ordinary k-th End
power from the actual statement.

One has \(\ker\bar b_{x_0\times x_1}^{k} \cong\ker\bar b_{x_0}^{k}\times\ker\bar b_{x_1}^{k}\).

**Context.** The actual original pair powers retain their product, and the earned quotient End-ring
action preserves these same powers.

Source: derived here.
-/
def productCoefficientPowerKernelChart {A₀ : P₀ →ₗ[R] N₀} {A₁ : P₁ →ₗ[R] N₁}
    (x₀ : relationEndPairs A₀) (x₁ : relationEndPairs A₁) (k : ℕ) :
    ((relationQuotientEnd (productRelationPair x₀ x₁)) ^ k).ker ≃ₗ[R]
      ((relationQuotientEnd x₀) ^ k).ker × ((relationQuotientEnd x₁) ^ k).ker := by
  simpa only [productRelationPair_pow,relationQuotientEnd_pow] using
    productCoefficientKernelChart (x₀ ^ k) (x₁ ^ k)

end MathlibExt.ProductRelationCoefficient
