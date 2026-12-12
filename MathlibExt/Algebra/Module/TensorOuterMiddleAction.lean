/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.Algebra.Module.AlgHomAction
public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.Algebra.Algebra.Opposite
public import Mathlib.Algebra.Module.Equiv.Opposite
public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.RingTheory.TensorProduct.Basic

/-!
# An enveloping action with an arbitrary middle semimodule

Let `k` be a commutative semiring and `A` a possibly noncommutative `k`-algebra.
For a `k`-semimodule `V`, reassociation and interchange identify
`A ⊗[k] (V ⊗[k] A)` with `(A ⊗[k] Aᵐᵒᵖ) ⊗[k] V`.

Transporting the regular left action on the latter tensor product gives an
enveloping action on the two outer factors. A pure scalar `l ⊗ op(r)` sends
`a ⊗ (x ⊗ b)` to `(l * a) ⊗ (x ⊗ (b * r))`. The middle semimodule is unrestricted,
and the scalar action is compatible with the original `k`-module structure.
-/

@[expose] public section
noncomputable section

open scoped TensorProduct
open MulOpposite

namespace TensorPower

universe u v w

variable (k : Type u) [CommSemiring k]

section Coordinates
variable (A : Type v) [AddCommMonoid A] [Module k A]

/-- Let `k` be a commutative semiring and `A` a `k`-semimodule. For a `k`-semimodule `V`, this is
the `k`-linear equivalence `A ⊗[k] (V ⊗[k] A) ≃ₗ[k] (A ⊗[k] Aᵐᵒᵖ) ⊗[k] V`, sending `a⊗(x⊗b)`
to `(a⊗op(b))⊗x`. -/
def outerTensorCoordinate (V : Type w) [AddCommMonoid V] [Module k V] :
    A ⊗[k] (V ⊗[k] A) ≃ₗ[k] (A ⊗[k] Aᵐᵒᵖ) ⊗[k] V :=
  (TensorProduct.assoc k A V A).symm.trans
    ((TensorProduct.congr (TensorProduct.comm k A V) (MulOpposite.opLinearEquiv k (M := A))).trans
      ((TensorProduct.assoc k V A Aᵐᵒᵖ).trans
        (TensorProduct.comm k V (A ⊗[k] Aᵐᵒᵖ))))

/-- Let `k` be a commutative semiring and `A` a `k`-semimodule. For a `k`-semimodule `V`, `a,b :
A`, and `x : V`, `outerTensorCoordinate k A V (a⊗(x⊗b))=(a⊗op(b))⊗x`. -/
theorem outerTensorCoordinate_tmul (V : Type w) [AddCommMonoid V] [Module k V]
    (a b : A) (x : V) :
    outerTensorCoordinate k A V (a ⊗ₜ[k] (x ⊗ₜ[k] b)) =
      (a ⊗ₜ[k] op b) ⊗ₜ[k] x := by
  simp only [outerTensorCoordinate, LinearEquiv.trans_apply, TensorProduct.assoc_symm_tmul,
    TensorProduct.congr_tmul, TensorProduct.comm_tmul, TensorProduct.assoc_tmul,
    MulOpposite.coe_opLinearEquiv]

end Coordinates

end TensorPower

namespace TensorProduct.OuterMiddleAction

universe u v w

variable (k : Type u) [CommSemiring k]


variable (A : Type v) [Semiring A] [Algebra k A]
variable (V : Type w) [AddCommMonoid V] [Module k V]

/-- The regular left action in enveloping coordinates, conjugated to the outer tensor product. -/
def representation :
    (A ⊗[k] Aᵐᵒᵖ) →ₐ[k] Module.End k (A ⊗[k] (V ⊗[k] A)) :=
  ((TensorPower.outerTensorCoordinate k A V).symm.conjAlgEquiv k).toAlgHom.comp
    (Algebra.lsmul (A := A ⊗[k] Aᵐᵒᵖ) k k ((A ⊗[k] Aᵐᵒᵖ) ⊗[k] V))

/-- The represented scalar acts by regular multiplication after applying the coordinate map. -/
theorem representation_apply (z : A ⊗[k] Aᵐᵒᵖ) (y : A ⊗[k] (V ⊗[k] A)) :
    representation k A V z y =
      (TensorPower.outerTensorCoordinate k A V).symm (z • TensorPower.outerTensorCoordinate k A V y) := rfl

/-- The enveloping semimodule structure obtained from the actual algebra representation. -/
@[instance_reducible]
def outerModule : Module (A ⊗[k] Aᵐᵒᵖ) (A ⊗[k] (V ⊗[k] A)) :=
  Module.compHom _ (representation k A V).toRingHom

/-- The transported enveloping action retains the original `k`-scalar compatibility. -/
theorem scalarTower :
    letI := outerModule k A V
    IsScalarTower k (A ⊗[k] Aᵐᵒᵖ) (A ⊗[k] (V ⊗[k] A)) :=
  AlgHom.moduleEnd_compHom_isScalarTower (representation k A V)

/-- A pure enveloping scalar multiplies the left outer factor on the left and the right
outer factor on the right; it leaves the middle semimodule factor unchanged. -/
theorem smul_tmul (l r a b : A) (x : V) :
    letI := outerModule k A V
    (l ⊗ₜ[k] op r) • (a ⊗ₜ[k] (x ⊗ₜ[k] b)) =
      (l * a) ⊗ₜ[k] (x ⊗ₜ[k] (b * r)) := by
  letI := outerModule k A V
  apply (TensorPower.outerTensorCoordinate k A V).injective
  change TensorPower.outerTensorCoordinate k A V
    (representation k A V (l ⊗ₜ[k] op r) (a ⊗ₜ[k] (x ⊗ₜ[k] b))) = _
  rw [representation_apply, LinearEquiv.apply_symm_apply,
    TensorPower.outerTensorCoordinate_tmul, TensorPower.outerTensorCoordinate_tmul]
  simp only [TensorProduct.smul_tmul', smul_eq_mul,
    Algebra.TensorProduct.tmul_mul_tmul, MulOpposite.op_mul]

end TensorProduct.OuterMiddleAction
