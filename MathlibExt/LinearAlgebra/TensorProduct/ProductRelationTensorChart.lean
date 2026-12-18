/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Quotient.ProductRelationCoefficientKernels
public import MathlibExt.LinearAlgebra.TensorProduct.RelationTensorChartCompatibility
public import Mathlib.LinearAlgebra.TensorProduct.Prod

/-!
# Actual tensor product relation charts retain original component quotient classes

The original product coefficient quotient chart tensors natively with M.
Native tensor distribution and both original tensor quotient charts then
identify the actual product relation tensor quotient with the two actual
component tensor relation quotients. Each original pure tensor class is
retained in both components.

The chart comes from native existing quotient and tensor equivalences,
without coefficient flatness or an expected product tensor comparison premise.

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

/-- **The actual product tensor relation quotient has its original component chart.**

**Local data.** Fix a commutative ring R and R-modules M,P_i,N_i in the declared independent
universes, with A_i:P_i→ₗ[R]N_i. Define J_i=TensorCoefficientQuotient.coefficientRange M (range
A_i), J=coefficientRange M (range(A_0.prodMap A_1)), Q_i=(M⊗[R]N_i)/J_i and Q=(M⊗[R](N_0×N_1))/J.
Set c_M=productTensorQuotientChart M A_0 A_1:Q≃ₗ[R]Q_0×Q_1. For action statements,
x_i∈relationEndPairs A_i and T_i=tensorRelationEnd M x_i.

The isomorphism is \(Q_{M,A_0\times A_1}\cong Q_{M,A_0}\times Q_{M,A_1}\).

**Context.** Here \(Q_{M,A}=(M\otimes N)/J_{M,\operatorname{range}A}\). The native tensor quotient
chart, original coefficient product chart, native prodRight and original component quotient charts
supply the actual comparison.

Source: derived here.
-/
def productTensorQuotientChart (M : Type vM) [AddCommGroup M] [Module R M]
    (A₀ : P₀ →ₗ[R] N₀) (A₁ : P₁ →ₗ[R] N₁) :
    ((M ⊗[R] (N₀ × N₁)) ⧸
      TensorCoefficientQuotient.coefficientRange M (LinearMap.range (A₀.prodMap A₁))) ≃ₗ[R]
    ((M ⊗[R] N₀) ⧸ TensorCoefficientQuotient.coefficientRange M (LinearMap.range A₀)) ×
      ((M ⊗[R] N₁) ⧸ TensorCoefficientQuotient.coefficientRange M (LinearMap.range A₁)) :=
  (TensorProduct.tensorQuotientEquiv M (LinearMap.range (A₀.prodMap A₁))).symm ≪≫ₗ
    (productQuotientChart A₀ A₁).lTensor M ≪≫ₗ
    TensorProduct.prodRight R R M (N₀ ⧸ LinearMap.range A₀) (N₁ ⧸ LinearMap.range A₁) ≪≫ₗ
    (TensorProduct.tensorQuotientEquiv M (LinearMap.range A₀)).prodCongr
      (TensorProduct.tensorQuotientEquiv M (LinearMap.range A₁))

/-- **The actual product tensor chart retains both original pure tensor quotient classes.**

**Local data.** Fix a commutative ring R and R-modules M,P_i,N_i in the declared independent
universes, with A_i:P_i→ₗ[R]N_i. Define J_i=TensorCoefficientQuotient.coefficientRange M (range
A_i), J=coefficientRange M (range(A_0.prodMap A_1)), Q_i=(M⊗[R]N_i)/J_i and Q=(M⊗[R](N_0×N_1))/J.
Set c_M=productTensorQuotientChart M A_0 A_1:Q≃ₗ[R]Q_0×Q_1. For action statements,
x_i∈relationEndPairs A_i and T_i=tensorRelationEnd M x_i. Fix m∈M and n=(n_0,n_1)∈N_0×N_1; the
displayed bracket is the native quotient class of the actual pure tensor.

One has \(c_M([m\otimes(n_0,n_1)])=([m\otimes n_0],[m\otimes n_1])\).

**Context.** Native tensor distribution and the original component quotient charts retain the same
original coefficient representatives.

Source: derived here.
-/
@[simp] theorem productTensorQuotientChart_mk_tmul (A₀ : P₀ →ₗ[R] N₀) (A₁ : P₁ →ₗ[R] N₁)
    (m : M) (n : N₀ × N₁) :
    productTensorQuotientChart M A₀ A₁ (Submodule.Quotient.mk (m ⊗ₜ[R] n)) =
      (Submodule.Quotient.mk (m ⊗ₜ[R] n.1),Submodule.Quotient.mk (m ⊗ₜ[R] n.2)) := by
  simp only [productTensorQuotientChart,LinearEquiv.trans_apply,
    TensorProduct.tensorQuotientEquiv_symm_apply_tmul_mk,LinearEquiv.lTensor_tmul,
    productQuotientChart_mk,TensorProduct.prodRight_tmul,LinearEquiv.prodCongr_apply,
    TensorProduct.tensorQuotientEquiv_apply_mk_tmul]

/-- **The actual product tensor chart retains original coefficient action.**

**Local data.** Fix a commutative ring R and R-modules M,P_i,N_i in the declared independent
universes, with A_i:P_i→ₗ[R]N_i. Define J_i=TensorCoefficientQuotient.coefficientRange M (range
A_i), J=coefficientRange M (range(A_0.prodMap A_1)), Q_i=(M⊗[R]N_i)/J_i and Q=(M⊗[R](N_0×N_1))/J.
Set c_M=productTensorQuotientChart M A_0 A_1:Q≃ₗ[R]Q_0×Q_1. For action statements,
x_i∈relationEndPairs A_i and T_i=tensorRelationEnd M x_i.

One has \(c_MT_{x_0\times x_1}=(T_{x_0}\times T_{x_1})c_M\).

**Context.** The original relation-pair coefficient maps act on native pure tensor quotient
representatives, and the original actual product chart retains them. No desired tensor End
comparison or coefficient flatness is a premise.

Source: derived here.
-/
theorem productTensorQuotientChart_action {A₀ : P₀ →ₗ[R] N₀} {A₁ : P₁ →ₗ[R] N₁}
    (x₀ : relationEndPairs A₀) (x₁ : relationEndPairs A₁) :
    (productTensorQuotientChart M A₀ A₁).toLinearMap.comp
        (tensorRelationEnd M (productRelationPair x₀ x₁)) =
      ((tensorRelationEnd M x₀).prodMap (tensorRelationEnd M x₁)).comp
        (productTensorQuotientChart M A₀ A₁).toLinearMap := by
  let F := (productTensorQuotientChart M A₀ A₁).toLinearMap.comp
    (tensorRelationEnd M (productRelationPair x₀ x₁))
  let G := ((tensorRelationEnd M x₀).prodMap (tensorRelationEnd M x₁)).comp
    (productTensorQuotientChart M A₀ A₁).toLinearMap
  let J := TensorCoefficientQuotient.coefficientRange M (LinearMap.range (A₀.prodMap A₁))
  have h : F.comp J.mkQ = G.comp J.mkQ := by
    apply TensorProduct.ext
    apply LinearMap.ext
    intro m
    apply LinearMap.ext
    intro n
    simp only [F,G,LinearMap.comp_apply,Submodule.mkQ_apply,tensorRelationEnd_mk,
      LinearMap.lTensor_tmul,productRelationPair_coefficient_value,
      productTensorQuotientChart_mk_tmul,LinearMap.prodMap_apply]
  apply LinearMap.ext
  intro q
  obtain ⟨t,rfl⟩ := J.mkQ_surjective q
  exact LinearMap.congr_fun h t

/-- **The actual product tensor quotient action retains both component values.**

**Local data.** Fix a commutative ring R and R-modules M,P_i,N_i in the declared independent
universes, with A_i:P_i→ₗ[R]N_i. Define J_i=TensorCoefficientQuotient.coefficientRange M (range
A_i), J=coefficientRange M (range(A_0.prodMap A_1)), Q_i=(M⊗[R]N_i)/J_i and Q=(M⊗[R](N_0×N_1))/J.
Set c_M=productTensorQuotientChart M A_0 A_1:Q≃ₗ[R]Q_0×Q_1. For action statements,
x_i∈relationEndPairs A_i and T_i=tensorRelationEnd M x_i. Fix an original tensor quotient class
\(q\in Q\).

One has \(c_M(T(q))=(T_0(c_M(q)_0),T_1(c_M(q)_1))\).

**Context.** The actual native product tensor chart action equation is evaluated at the same
original tensor quotient class \(q\).

Source: derived here.
-/
theorem productTensorQuotientChart_action_value {A₀ : P₀ →ₗ[R] N₀} {A₁ : P₁ →ₗ[R] N₁}
    (x₀ : relationEndPairs A₀) (x₁ : relationEndPairs A₁)
    (q : (M ⊗[R] (N₀ × N₁)) ⧸
      TensorCoefficientQuotient.coefficientRange M (LinearMap.range (A₀.prodMap A₁))) :
    productTensorQuotientChart M A₀ A₁ (tensorRelationEnd M (productRelationPair x₀ x₁) q) =
      (tensorRelationEnd M x₀ (productTensorQuotientChart M A₀ A₁ q).1,
        tensorRelationEnd M x₁ (productTensorQuotientChart M A₀ A₁ q).2) :=
  LinearMap.congr_fun (productTensorQuotientChart_action (M := M) x₀ x₁) q

/-- **The actual tensor product chart retains every original component End power.**

**Local data.** Fix a commutative ring R and R-modules M,P_i,N_i in the declared independent
universes, with A_i:P_i→ₗ[R]N_i. Define J_i=TensorCoefficientQuotient.coefficientRange M (range
A_i), J=coefficientRange M (range(A_0.prodMap A_1)), Q_i=(M⊗[R]N_i)/J_i and Q=(M⊗[R](N_0×N_1))/J.
Set c_M=productTensorQuotientChart M A_0 A_1:Q≃ₗ[R]Q_0×Q_1. For action statements,
x_i∈relationEndPairs A_i and T_i=tensorRelationEnd M x_i. Fix k∈ℕ; every displayed power is the
ordinary k-th End power from the actual statement.

One has \(c_MT_{x_0\times x_1}^{k}=(T_{x_0}^{k}\times T_{x_1}^{k})c_M\).

**Context.** The original pair ring power law and earned tensor action ring power laws transport the
original actual product chart equation.

Source: derived here.
-/
theorem productTensorQuotientChart_power_action {A₀ : P₀ →ₗ[R] N₀} {A₁ : P₁ →ₗ[R] N₁}
    (x₀ : relationEndPairs A₀) (x₁ : relationEndPairs A₁) (k : ℕ) :
    (productTensorQuotientChart M A₀ A₁).toLinearMap.comp
        ((tensorRelationEnd M (productRelationPair x₀ x₁)) ^ k) =
      (((tensorRelationEnd M x₀) ^ k).prodMap ((tensorRelationEnd M x₁) ^ k)).comp
        (productTensorQuotientChart M A₀ A₁).toLinearMap := by
  simpa only [productRelationPair_pow,tensorRelationEnd_pow] using
    productTensorQuotientChart_action (M := M) (x₀ ^ k) (x₁ ^ k)

end MathlibExt.ProductRelationCoefficient
