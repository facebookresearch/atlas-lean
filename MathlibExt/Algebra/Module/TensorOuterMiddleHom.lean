/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Module.TensorOuterMiddleModuleCoordinate
public import MathlibExt.LinearAlgebra.TensorProduct.ScalarExtensionHom

/-!
# Universal Hom for an outer enveloping action

Let `k` be a commutative semiring, let `A` be a possibly noncommutative
`k`-algebra, and let `V` be a `k`-semimodule. Write `E = A ⊗[k] Aᵐᵒᵖ`.
For an `E`-semimodule `M` with compatible `k`-scalars, the transported outer
action identifies `E`-linear maps `A ⊗[k] (V ⊗[k] A) → M` with `k`-linear
maps `V → M`.

The forward map evaluates at `1 ⊗ (v ⊗ 1)`. The inverse sends
`a ⊗ (v ⊗ b)` to `(a ⊗ op(b)) • g(v)`. No commutativity of `A` or `E`,
nor finiteness or flatness of `V`, is required.
-/

@[expose] public section
noncomputable section

open scoped TensorProduct
open MulOpposite

namespace TensorProduct.OuterMiddleAction

universe u v w z t

variable (k : Type u) [CommSemiring k]
variable (A : Type v) [Semiring A] [Algebra k A]
variable (V : Type w) [AddCommMonoid V] [Module k V]
variable (M : Type z) [AddCommMonoid M] [Module k M]
  [Module (A ⊗[k] Aᵐᵒᵖ) M] [IsScalarTower k (A ⊗[k] Aᵐᵒᵖ) M]

/-- The constructed enveloping-linear coordinate and native scalar-extension Hom
equivalence give the universal Hom equivalence for the actual outer action. -/
def homEquiv :
    letI := outerModule k A V
    letI := scalarTower k A V
    (A ⊗[k] (V ⊗[k] A) →ₗ[A ⊗[k] Aᵐᵒᵖ] M) ≃ₗ[k] (V →ₗ[k] M) := by
  letI := outerModule k A V
  letI := scalarTower k A V
  exact (LinearEquiv.congrLeft M k (coordinateModuleEquiv k A V)).trans
    (TensorProduct.AlgebraTensorModule.regularTensorHomEquiv k (A ⊗[k] Aᵐᵒᵖ) V M)

/-- An outer-module map is extracted on the two unit outer factors. -/
@[simp]
theorem homEquiv_apply
    (f : letI := outerModule k A V
      A ⊗[k] (V ⊗[k] A) →ₗ[A ⊗[k] Aᵐᵒᵖ] M) (x : V) :
    letI := outerModule k A V
    letI := scalarTower k A V
    homEquiv k A V M f x = f ((1 : A) ⊗ₜ[k] (x ⊗ₜ[k] (1 : A))) := by
  letI := outerModule k A V
  letI := scalarTower k A V
  change f ((coordinateModuleEquiv k A V).symm
      ((1 : A ⊗[k] Aᵐᵒᵖ) ⊗ₜ[k] x)) = _
  congr 1
  apply (coordinateModuleEquiv k A V).injective
  simpa only [LinearEquiv.apply_symm_apply, Algebra.TensorProduct.one_def,
    MulOpposite.op_one] using (coordinateModuleEquiv_tmul k A V (1 : A) (1 : A) x).symm

/-- The inverse universal map uses the actual enveloping scalar on a pure tensor. -/
@[simp]
theorem homEquiv_symm_tmul (g : V →ₗ[k] M) (a b : A) (x : V) :
    letI := outerModule k A V
    letI := scalarTower k A V
    (homEquiv k A V M).symm g (a ⊗ₜ[k] (x ⊗ₜ[k] b)) =
      (a ⊗ₜ[k] op b) • g x := by
  letI := outerModule k A V
  letI := scalarTower k A V
  change (TensorProduct.AlgebraTensorModule.regularTensorHomEquiv
      k (A ⊗[k] Aᵐᵒᵖ) V M).symm g
        (coordinateModuleEquiv k A V (a ⊗ₜ[k] (x ⊗ₜ[k] b))) = _
  simp only [coordinateModuleEquiv_tmul,
    TensorProduct.AlgebraTensorModule.regularTensorHomEquiv_symm_tmul]

variable (N : Type t) [AddCommMonoid N] [Module k N]
  [Module (A ⊗[k] Aᵐᵒᵖ) N] [IsScalarTower k (A ⊗[k] Aᵐᵒᵖ) N]

/-- Postcomposition by an enveloping-linear coefficient map agrees with
postcomposition of the extracted `k`-linear map. -/
theorem homEquiv_postcomp (ψ : M →ₗ[A ⊗[k] Aᵐᵒᵖ] N)
    (f : letI := outerModule k A V
      A ⊗[k] (V ⊗[k] A) →ₗ[A ⊗[k] Aᵐᵒᵖ] M) :
    letI := outerModule k A V
    letI := scalarTower k A V
    homEquiv k A V N (ψ.comp f) =
      (ψ.restrictScalars k).comp (homEquiv k A V M f) := by
  letI := outerModule k A V
  letI := scalarTower k A V
  ext x
  simp only [homEquiv_apply, LinearMap.comp_apply]

end TensorProduct.OuterMiddleAction
