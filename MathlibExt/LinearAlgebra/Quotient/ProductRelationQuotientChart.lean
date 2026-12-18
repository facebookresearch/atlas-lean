/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Quotient.ProductRelationEndPairs
public import MathlibExt.LinearAlgebra.Quotient.RelationCoefficientEndAction
public import Mathlib.LinearAlgebra.Isomorphisms

/-!
# The native quotient product chart retains actual relation coefficient actions

Native coefficient quotient projections form an actual product projection.
Its kernel is the actual product relation image and it is surjective.
The existing native first-isomorphism theorem therefore gives the original
product coefficient quotient chart, retaining each original pair of classes.

Actual relation coefficient actions commute with that chart. Their original
power actions retain the two actual component End values and their order.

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

/-- **The original coefficient product projection has the actual product relation kernel.**

**Local data.** Fix a ring R, R-modules P_i,N_i and maps A_i:P_i→ₗ[R]N_i. Set C_i=N_i/range A_i,
C=(N_0×N_1)/range(A_0.prodMap A_1), π_i=(range A_i).mkQ, and c=productQuotientChart A_0
A_1:C≃ₗ[R]C_0×C_1. For action statements, x_i∈relationEndPairs A_i and bar b_i=relationQuotientEnd
x_i.

One has \(\ker(\pi_0\times\pi_1)=\operatorname{range}(A_0\times A_1)\).

**Context.** Native ker_prodMap, quotient projection kernels and range_prodMap retain both actual
original relation images.

Source: derived here.
-/
theorem productProjection_kernel (A₀ : P₀ →ₗ[R] N₀) (A₁ : P₁ →ₗ[R] N₁) :
    LinearMap.ker ((LinearMap.range A₀).mkQ.prodMap (LinearMap.range A₁).mkQ) =
      LinearMap.range (A₀.prodMap A₁) := by
  rw [LinearMap.ker_prodMap,Submodule.ker_mkQ,Submodule.ker_mkQ,LinearMap.range_prodMap]

/-- **The original coefficient product projection is surjective.**

**Local data.** Fix a ring R, R-modules P_i,N_i and maps A_i:P_i→ₗ[R]N_i. Set C_i=N_i/range A_i,
C=(N_0×N_1)/range(A_0.prodMap A_1), π_i=(range A_i).mkQ, and c=productQuotientChart A_0
A_1:C≃ₗ[R]C_0×C_1. For action statements, x_i∈relationEndPairs A_i and bar b_i=relationQuotientEnd
x_i.

Every original pair \(([n_0],[n_1])\) has preimage \((n_0,n_1)\).

**Context.** Both native original quotient projections are surjective; the actual component
representatives are retained independently.

Source: derived here.
-/
theorem productProjection_surjective (A₀ : P₀ →ₗ[R] N₀) (A₁ : P₁ →ₗ[R] N₁) :
    Function.Surjective ((LinearMap.range A₀).mkQ.prodMap (LinearMap.range A₁).mkQ) := by
  rintro ⟨q₀,q₁⟩
  obtain ⟨n₀,rfl⟩ := (LinearMap.range A₀).mkQ_surjective q₀
  obtain ⟨n₁,rfl⟩ := (LinearMap.range A₁).mkQ_surjective q₁
  exact ⟨(n₀,n₁),rfl⟩

/-- **The actual original product coefficient quotient has its native chart.**

**Local data.** Fix a ring R, R-modules P_i,N_i and maps A_i:P_i→ₗ[R]N_i. Set C_i=N_i/range A_i,
C=(N_0×N_1)/range(A_0.prodMap A_1), π_i=(range A_i).mkQ, and c=productQuotientChart A_0
A_1:C≃ₗ[R]C_0×C_1. For action statements, x_i∈relationEndPairs A_i and bar b_i=relationQuotientEnd
x_i.

The isomorphism is \((N_0\times N_1)/\operatorname{range}(A_0\times A_1)
\cong(N_0/\operatorname{range}A_0)\times(N_1/\operatorname{range}A_1)\).

**Context.** The native quotient-kernel isomorphism uses the actual surjective product projection
and its proved original relation kernel; no expected chart is assumed.

Source: derived here.
-/
def productQuotientChart (A₀ : P₀ →ₗ[R] N₀) (A₁ : P₁ →ₗ[R] N₁) :
    ((N₀ × N₁) ⧸ LinearMap.range (A₀.prodMap A₁)) ≃ₗ[R]
      (N₀ ⧸ LinearMap.range A₀) × (N₁ ⧸ LinearMap.range A₁) :=
  (Submodule.quotEquivOfEq _ _ (productProjection_kernel A₀ A₁).symm) ≪≫ₗ
    ((LinearMap.range A₀).mkQ.prodMap (LinearMap.range A₁).mkQ).quotKerEquivOfSurjective
      (productProjection_surjective A₀ A₁)

/-- **The actual original quotient product chart retains both original classes.**

**Local data.** Fix a ring R, R-modules P_i,N_i and maps A_i:P_i→ₗ[R]N_i. Set C_i=N_i/range A_i,
C=(N_0×N_1)/range(A_0.prodMap A_1), π_i=(range A_i).mkQ, and c=productQuotientChart A_0
A_1:C≃ₗ[R]C_0×C_1. For action statements, x_i∈relationEndPairs A_i and bar b_i=relationQuotientEnd
x_i. Fix n=(n_0,n_1)∈N_0×N_1; brackets denote the actual native quotient classes.

One has \(c([n_0,n_1])=([n_0],[n_1])\).

**Context.** Both original quotient maps and the actual native first-isomorphism theorem retain the
component class representatives.

Source: derived here.
-/
@[simp] theorem productQuotientChart_mk (A₀ : P₀ →ₗ[R] N₀) (A₁ : P₁ →ₗ[R] N₁)
    (n : N₀ × N₁) : productQuotientChart A₀ A₁ (Submodule.Quotient.mk n) =
      (Submodule.Quotient.mk n.1,Submodule.Quotient.mk n.2) := rfl

/-- **The actual product quotient chart retains original coefficient action.**

**Local data.** Fix a ring R, R-modules P_i,N_i and maps A_i:P_i→ₗ[R]N_i. Set C_i=N_i/range A_i,
C=(N_0×N_1)/range(A_0.prodMap A_1), π_i=(range A_i).mkQ, and c=productQuotientChart A_0
A_1:C≃ₗ[R]C_0×C_1. For action statements, x_i∈relationEndPairs A_i and bar b_i=relationQuotientEnd
x_i.

One has \(c\bar b_{x_0\times x_1}=(\bar b_{x_0}\times\bar b_{x_1})c\).

**Context.** The actual original pair components act on retained coefficient classes. No commutative
End-ring or desired action comparison is imposed.

Source: derived here.
-/
theorem productQuotientChart_action {A₀ : P₀ →ₗ[R] N₀} {A₁ : P₁ →ₗ[R] N₁}
    (x₀ : relationEndPairs A₀) (x₁ : relationEndPairs A₁) :
    (productQuotientChart A₀ A₁).toLinearMap.comp
        (relationQuotientEnd (productRelationPair x₀ x₁)) =
      ((relationQuotientEnd x₀).prodMap (relationQuotientEnd x₁)).comp
        (productQuotientChart A₀ A₁).toLinearMap := by
  apply LinearMap.ext
  intro q
  obtain ⟨n,rfl⟩ := (LinearMap.range (A₀.prodMap A₁)).mkQ_surjective q
  rfl

/-- **The actual original product quotient action retains both component values.**

**Local data.** Fix a ring R, R-modules P_i,N_i and maps A_i:P_i→ₗ[R]N_i. Set C_i=N_i/range A_i,
C=(N_0×N_1)/range(A_0.prodMap A_1), π_i=(range A_i).mkQ, and c=productQuotientChart A_0
A_1:C≃ₗ[R]C_0×C_1. For action statements, x_i∈relationEndPairs A_i and bar b_i=relationQuotientEnd
x_i. Fix an original quotient class \(q\in C\).

One has \(c(\bar b(q))=(\bar b_0(c(q)_0),\bar b_1(c(q)_1))\).

**Context.** This is the original coefficient chart action equation evaluated at the actual original
quotient class \(q\).

Source: derived here.
-/
theorem productQuotientChart_action_value {A₀ : P₀ →ₗ[R] N₀} {A₁ : P₁ →ₗ[R] N₁}
    (x₀ : relationEndPairs A₀) (x₁ : relationEndPairs A₁)
    (q : (N₀ × N₁) ⧸ LinearMap.range (A₀.prodMap A₁)) :
    productQuotientChart A₀ A₁ (relationQuotientEnd (productRelationPair x₀ x₁) q) =
      (relationQuotientEnd x₀ (productQuotientChart A₀ A₁ q).1,
        relationQuotientEnd x₁ (productQuotientChart A₀ A₁ q).2) :=
  LinearMap.congr_fun (productQuotientChart_action x₀ x₁) q

/-- **The actual quotient product chart retains every original component power action.**

**Local data.** Fix a ring R, R-modules P_i,N_i and maps A_i:P_i→ₗ[R]N_i. Set C_i=N_i/range A_i,
C=(N_0×N_1)/range(A_0.prodMap A_1), π_i=(range A_i).mkQ, and c=productQuotientChart A_0
A_1:C≃ₗ[R]C_0×C_1. For action statements, x_i∈relationEndPairs A_i and bar b_i=relationQuotientEnd
x_i. Fix k∈ℕ; every displayed power is the ordinary k-th End power from the actual statement.

One has \(c\bar b_{x_0\times x_1}^{k} =(\bar b_{x_0}^{k}\times\bar b_{x_1}^{k})c\).

**Context.** Apply original action compatibility to the actual pair powers, then reuse the earned
relation-pair and quotient-action native ring power laws.

Source: derived here.
-/
theorem productQuotientChart_power_action {A₀ : P₀ →ₗ[R] N₀} {A₁ : P₁ →ₗ[R] N₁}
    (x₀ : relationEndPairs A₀) (x₁ : relationEndPairs A₁) (k : ℕ) :
    (productQuotientChart A₀ A₁).toLinearMap.comp
        ((relationQuotientEnd (productRelationPair x₀ x₁)) ^ k) =
      (((relationQuotientEnd x₀) ^ k).prodMap ((relationQuotientEnd x₁) ^ k)).comp
        (productQuotientChart A₀ A₁).toLinearMap := by
  simpa only [productRelationPair_pow,relationQuotientEnd_pow] using
    productQuotientChart_action (x₀ ^ k) (x₁ ^ k)

end MathlibExt.ProductRelationCoefficient
