/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Quotient.ProductFiniteRelationPresentation

/-!
# Actual tensorized relation pairs retain product relation squares

Tensoring an original relation map and its actual End pair retains the
original coefficient/relation square by native tensor composition. Native
tensor distribution identifies the original tensor product relation map
with the two actual component tensor relation maps.

No tensor injectivity, flatness or expected End-pair comparison is assumed.
Both original relation data and the actual product distribution chart are retained.

Source: derived here.
-/

@[expose] public noncomputable section

open scoped TensorProduct

universe uR vM vP vN vP₀ vP₁ vN₀ vN₁

namespace MathlibExt.ProductRelationCoefficient

open FiniteRelationCoefficient

variable {R : Type uR} [CommRing R]
variable {M : Type vM} [AddCommGroup M] [Module R M]
variable {P : Type vP} [AddCommGroup P] [Module R P]
variable {N : Type vN} [AddCommGroup N] [Module R N]
variable {P₀ : Type vP₀} [AddCommGroup P₀] [Module R P₀]
variable {P₁ : Type vP₁} [AddCommGroup P₁] [Module R P₁]
variable {N₀ : Type vN₀} [AddCommGroup N₀] [Module R N₀]
variable {N₁ : Type vN₁} [AddCommGroup N₁] [Module R N₁]

/-- **An actual original relation End pair gives the native tensorized relation pair.**

**Local data.** Fix a commutative ring R and R-modules M,P,N with A:P→ₗ[R]N and
x=(b,d)∈relationEndPairs A, so b∘A=A∘d. The tensorized relation is A.lTensor M:M⊗[R]P→ₗ[R]M⊗[R]N.
For the product-square declaration, use the actual component maps A_i:P_i→ₗ[R]N_i and distribution
charts d_P=TensorProduct.prodRight R R M P_0 P_1 and d_N=TensorProduct.prodRight R R M N_0 N_1.

From \(bA=Ad\), one obtains \((1_M\otimes b)(1_M\otimes A)=(1_M\otimes A)(1_M\otimes d)\).

**Context.** The native tensorized maps retain the original coefficient/relation square by tensor
composition, without an expected tensor action being prescribed.

Source: derived here.
-/
def tensorizedRelationPair (M : Type vM) [AddCommGroup M] [Module R M]
    {A : P →ₗ[R] N} (x : relationEndPairs A) : relationEndPairs (A.lTensor M) :=
  ⟨((coefficientEnd x).lTensor M,(relationEnd x).lTensor M),by
    rw [← LinearMap.lTensor_comp,relationEndPair_square,LinearMap.lTensor_comp]⟩

/-- **The actual tensorized coefficient pair retains original pure tensor values.**

**Local data.** Fix a commutative ring R and R-modules M,P,N with A:P→ₗ[R]N and
x=(b,d)∈relationEndPairs A, so b∘A=A∘d. The tensorized relation is A.lTensor M:M⊗[R]P→ₗ[R]M⊗[R]N.
For the product-square declaration, use the actual component maps A_i:P_i→ₗ[R]N_i and distribution
charts d_P=TensorProduct.prodRight R R M P_0 P_1 and d_N=TensorProduct.prodRight R R M N_0 N_1.

One has \(b_{M,x}(m\otimes n)=m\otimes b_x(n)\).

**Context.** This is native lTensor evaluation on the original coefficient End, preserving all
actual tensor representatives.

Source: derived here.
-/
@[simp] theorem tensorizedRelationPair_coefficient_tmul {A : P →ₗ[R] N}
    (x : relationEndPairs A) (m : M) (n : N) :
    coefficientEnd (tensorizedRelationPair M x) (m ⊗ₜ[R] n) =
      m ⊗ₜ[R] coefficientEnd x n := rfl

/-- **Actual tensorization of relation pairs is an earned native ring homomorphism.**

**Local data.** Fix a commutative ring R and R-modules M,P,N with A:P→ₗ[R]N and
x=(b,d)∈relationEndPairs A, so b∘A=A∘d. The tensorized relation is A.lTensor M:M⊗[R]P→ₗ[R]M⊗[R]N.
For the product-square declaration, use the actual component maps A_i:P_i→ₗ[R]N_i and distribution
charts d_P=TensorProduct.prodRight R R M P_0 P_1 and d_N=TensorProduct.prodRight R R M N_0 N_1.

The map \(x\mapsto(1_M\otimes b_x,1_M\otimes d_x)\) preserves \(0,1,+,\times\) into the actual
tensorized relation-pair ring.

**Context.** Native tensor zero/addition/identity/multiplication laws retain both original End
components. The original relation square is already proved under tensoring.

Source: derived here.
-/
def tensorizedRelationPairRingHom (M : Type vM) [AddCommGroup M] [Module R M]
    (A : P →ₗ[R] N) : relationEndPairs A →+* relationEndPairs (A.lTensor M) where
  toFun := tensorizedRelationPair M
  map_zero' := by
    apply Subtype.ext
    apply Prod.ext <;> simp only [tensorizedRelationPair,LinearMap.lTensor_zero]
  map_one' := by
    apply Subtype.ext
    apply Prod.ext <;> simp only [tensorizedRelationPair,LinearMap.lTensor_id]
  map_add' := by
    intro x y
    apply Subtype.ext
    apply Prod.ext <;> simp only [tensorizedRelationPair,LinearMap.lTensor_add]
  map_mul' := by
    intro x y
    apply Subtype.ext
    apply Prod.ext <;> simp only [tensorizedRelationPair,LinearMap.lTensor_mul]

/-- **The actual tensor product relation map retains native component distribution.**

**Local data.** Fix a commutative ring R and R-modules M,P,N with A:P→ₗ[R]N and
x=(b,d)∈relationEndPairs A, so b∘A=A∘d. The tensorized relation is A.lTensor M:M⊗[R]P→ₗ[R]M⊗[R]N.
For the product-square declaration, use the actual component maps A_i:P_i→ₗ[R]N_i and distribution
charts d_P=TensorProduct.prodRight R R M P_0 P_1 and d_N=TensorProduct.prodRight R R M N_0 N_1.

One has \(d_N(1_M\otimes(A_0\times A_1)) =((1_M\otimes A_0)\times(1_M\otimes A_1))d_P\).

**Context.** The original maps and native prodRight charts retain the same actual pure tensor
components, without flatness or a desired map comparison premise.

Source: derived here.
-/
theorem tensorProductRelation_square (A₀ : P₀ →ₗ[R] N₀) (A₁ : P₁ →ₗ[R] N₁) :
    (TensorProduct.prodRight R R M N₀ N₁).toLinearMap.comp ((A₀.prodMap A₁).lTensor M) =
      ((A₀.lTensor M).prodMap (A₁.lTensor M)).comp
        (TensorProduct.prodRight R R M P₀ P₁).toLinearMap := by
  apply TensorProduct.ext
  apply LinearMap.ext
  intro m
  apply LinearMap.ext
  intro p
  rfl

end MathlibExt.ProductRelationCoefficient
