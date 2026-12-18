/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.TensorProduct.RelationTensorCoefficientAction

/-!
# Native tensor relation charts retain the actual coefficient quotient action

The published native tensor quotient chart identifies M tensor N/range(A)
with the original coefficient-range quotient of M tensor N. Its original
coefficient-map square identifies the tensor image of the actual relation
quotient End with the earned tensor relation End action.

Every original pair power retains the same actual chart equation. This
reuses the native chart and published quotient naturality, without a new
endomorphism or tensor quotient factory.

Source: derived here.
-/

@[expose] public noncomputable section

open scoped TensorProduct

universe uR vM vP vN

namespace MathlibExt.FiniteRelationCoefficient

variable {R : Type uR} [CommRing R]
variable {M : Type vM} [AddCommGroup M] [Module R M]
variable {P : Type vP} [AddCommGroup P] [Module R P]
variable {N : Type vN} [AddCommGroup N] [Module R N]

/-- **The native tensor quotient chart intertwines the actual relation coefficient End.**
For \(c_A:M\otimes(N/\operatorname{range}A)\cong(M\otimes N)/J\),
one has \(c_A(1_M\otimes\bar b_x)=T_xc_A\).

**Context.** The original relation square \(bA=Ad\) supplies actual
coefficient-image preservation. The chart is the existing native tensorQuotientEquiv.

Source: derived here. -/
theorem tensorRelationChart_square {A : P →ₗ[R] N} (x : relationEndPairs A) :
    (TensorProduct.tensorQuotientEquiv M (LinearMap.range A)).toLinearMap.comp
        ((relationQuotientEnd x).lTensor M) =
      (tensorRelationEnd M x).comp
        (TensorProduct.tensorQuotientEquiv M (LinearMap.range A)).toLinearMap :=
  TensorCoefficientQuotient.tensorQuotientChart_coefficient_square
    (LinearMap.range A) (LinearMap.range A) (coefficientEnd x) (coefficientEnd_preserves_range x)

/-- **The native actual chart retains every original relation-pair power.**
For each \(k\), one has \(c_A(1_M\otimes\bar b_x^k)=T_x^kc_A\).

**Context.** Apply the proved chart square to the actual pair
\(x^k\), then reuse both earned native ring-action power laws.

Source: derived here. -/
theorem tensorRelationChart_power_square {A : P →ₗ[R] N} (x : relationEndPairs A) (k : ℕ) :
    (TensorProduct.tensorQuotientEquiv M (LinearMap.range A)).toLinearMap.comp
        (((relationQuotientEnd x) ^ k).lTensor M) =
      ((tensorRelationEnd M x) ^ k).comp
        (TensorProduct.tensorQuotientEquiv M (LinearMap.range A)).toLinearMap := by
  simpa only [relationQuotientEnd_pow, tensorRelationEnd_pow] using
    (tensorRelationChart_square (M := M) (x ^ k))

/-- **A zero tensor relation End is exactly zero of the original quotient End after tensoring.**
One has \(T_x=0\iff(1_M\otimes\bar b_x)=0\).

**Context.** The native actual chart is bijective. Its original
intertwining square reflects zero in both directions without a desired comparison premise.

Source: derived here. -/
theorem tensorRelationEnd_zero_iff {A : P →ₗ[R] N} (x : relationEndPairs A) :
    tensorRelationEnd M x = 0 ↔ (relationQuotientEnd x).lTensor M = 0 := by
  have h := tensorRelationChart_square (M := M) x
  constructor
  · intro hz
    apply LinearMap.ext
    intro t
    apply (TensorProduct.tensorQuotientEquiv M (LinearMap.range A)).injective
    have ht := LinearMap.congr_fun h t
    change (TensorProduct.tensorQuotientEquiv M (LinearMap.range A))
      ((relationQuotientEnd x).lTensor M t) = tensorRelationEnd M x
        ((TensorProduct.tensorQuotientEquiv M (LinearMap.range A)) t) at ht
    rw [hz, LinearMap.zero_apply] at ht
    simpa only [map_zero] using ht
  · intro hz
    apply LinearMap.ext
    intro q
    obtain ⟨t, rfl⟩ := (TensorProduct.tensorQuotientEquiv M (LinearMap.range A)).surjective q
    have ht := LinearMap.congr_fun h t
    change (TensorProduct.tensorQuotientEquiv M (LinearMap.range A))
      ((relationQuotientEnd x).lTensor M t) = tensorRelationEnd M x
        ((TensorProduct.tensorQuotientEquiv M (LinearMap.range A)) t) at ht
    rw [hz, LinearMap.zero_apply, map_zero] at ht
    exact ht.symm

end MathlibExt.FiniteRelationCoefficient
