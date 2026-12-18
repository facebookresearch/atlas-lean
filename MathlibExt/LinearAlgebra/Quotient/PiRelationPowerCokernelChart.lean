/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Quotient.PiRelationCoefficientRangeChart

/-!
# Original indexed operator power ranges and cokernels

Ordinary coupled relation-pair powers give the actual original operator powers.
The already earned original range and cokernel charts apply to those powers,
retaining the original quotient carriers without a nilpotence premise.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uI vP vN

namespace MathlibExt.PiRelationRange

open FiniteRelationCoefficient PiRelationCoefficient

variable {R : Type uR} [Ring R] {I : Type uI}
variable {P : I → Type vP} [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
variable {N : I → Type vN} [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]

/-- **Actual ordinary-power ranges have the earned original component chart.**
For original \(A_i:P_i\to_R N_i\), paired \(x_i\), and \(n\in\mathbb N\),
let \(b_\Pi=\operatorname{relationQuotientEnd}(\Phi(x))\) and
\(b_i=\operatorname{relationQuotientEnd}(x_i)\). Then
\(\operatorname{range}(b_\Pi^n)\simeq_R\prod_i\operatorname{range}(b_i^n)\).

Source: derived here.
-/
def piRelationPowerRangeChart (A : ∀ i, P i →ₗ[R] N i)
    (x : ∀ i, relationEndPairs (A i)) (n : ℕ) :
    LinearMap.range ((relationQuotientEnd (piRelationPair A x)) ^ n) ≃ₗ[R]
      ∀ i, LinearMap.range ((relationQuotientEnd (x i)) ^ n) := by
  simpa only [piRelationPair_pow, relationQuotientEnd_pow] using
    piRelationCoefficientRangeChart A (fun i => x i ^ n)

/-- **Original ordinary-power cokernels retain their actual component quotients.**
For the same data and \(C_\Pi=(\prod_iN_i)/\operatorname{range}A_\Pi\),
\(C_i=N_i/\operatorname{range}A_i\), the earned chart gives
\(C_\Pi/\operatorname{range}(b_\Pi^n)\simeq_R
\prod_i(C_i/\operatorname{range}(b_i^n))\), with actual ordinary End powers.

Source: derived here.
-/
def piRelationPowerCokernelChart (A : ∀ i, P i →ₗ[R] N i)
    (x : ∀ i, relationEndPairs (A i)) (n : ℕ) :
    (((∀ i, N i) ⧸ LinearMap.range (LinearMap.piMap A)) ⧸
      LinearMap.range ((relationQuotientEnd (piRelationPair A x)) ^ n)) ≃ₗ[R]
      ∀ i, (N i ⧸ LinearMap.range (A i)) ⧸
        LinearMap.range ((relationQuotientEnd (x i)) ^ n) := by
  simpa only [piRelationPair_pow, relationQuotientEnd_pow] using
    piRelationCoefficientCokernelChart A (fun i => x i ^ n)

end MathlibExt.PiRelationRange
