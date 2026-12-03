/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.TensorProduct.FaithfullyFlatCech
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.Tactic.NormNum

/-!
# Integer-product boundaries of the Čech tensor complex

The coefficient algebra is ℤ × ℤ with its diagonal ℤ-algebra structure.
The idempotent (1, 0) and two coordinate functionals distinguish the ordered
terms of the overlap difference. Contraction multiplies both coefficient
coordinates before applying the tensor unitors.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped TensorProduct

namespace CechBoundaryConsumer

private abbrev Coeff := ℤ × ℤ

/-- Evaluate one coefficient coordinate and then multiply by the module element. -/
private def coordinate (p : Coeff →ₗ[ℤ] ℤ) : Coeff ⊗[ℤ] ℤ →ₗ[ℤ] ℤ :=
  (TensorProduct.lid ℤ ℤ).toLinearMap.comp
    (TensorProduct.map p (LinearMap.id : ℤ →ₗ[ℤ] ℤ))

/-- Evaluate the chosen outer and inner coefficient coordinates of a double tensor. -/
private def overlapCoordinate (p q : Coeff →ₗ[ℤ] ℤ) :
    Coeff ⊗[ℤ] (Coeff ⊗[ℤ] ℤ) →ₗ[ℤ] ℤ :=
  (TensorProduct.lid ℤ ℤ).toLinearMap.comp (TensorProduct.map p (coordinate q))

-- The unit uses the actual multiplicative unit (1, 1), not either idempotent.
example :
    TensorProduct.cechUnit ℤ Coeff ℤ 3 = (1 : Coeff) ⊗ₜ[ℤ] (3 : ℤ) := by
  rfl

example :
    coordinate (LinearMap.fst ℤ ℤ ℤ) (TensorProduct.cechUnit ℤ Coeff ℤ 3) = 3 ∧
      coordinate (LinearMap.snd ℤ ℤ ℤ) (TensorProduct.cechUnit ℤ Coeff ℤ 3) = 3 := by
  constructor <;> norm_num [coordinate, TensorProduct.cechUnit, LinearMap.comp_apply]

-- On (1, 0), the first-outer/second-inner overlap coordinate is +1.
example :
    overlapCoordinate (LinearMap.fst ℤ ℤ ℤ) (LinearMap.snd ℤ ℤ ℤ)
      (TensorProduct.cechDifference ℤ Coeff ℤ (((1, 0) : Coeff) ⊗ₜ[ℤ] (1 : ℤ))) = 1 := by
  rw [TensorProduct.cechDifference_tmul]
  norm_num [overlapCoordinate, coordinate, LinearMap.comp_apply]

-- The opposite ordered coordinate is -1; swapping the overlap terms fails both checks.
example :
    overlapCoordinate (LinearMap.snd ℤ ℤ ℤ) (LinearMap.fst ℤ ℤ ℤ)
      (TensorProduct.cechDifference ℤ Coeff ℤ (((1, 0) : Coeff) ⊗ₜ[ℤ] (1 : ℤ))) = -1 := by
  rw [TensorProduct.cechDifference_tmul]
  norm_num [overlapCoordinate, coordinate, LinearMap.comp_apply]

-- A scalar unit has zero overlap difference in this nontrivial product algebra.
example :
    TensorProduct.cechDifference ℤ Coeff ℤ (TensorProduct.cechUnit ℤ Coeff ℤ 3) = 0 := by
  change TensorProduct.cechDifference ℤ Coeff ℤ ((1 : Coeff) ⊗ₜ[ℤ] (3 : ℤ)) = 0
  rw [TensorProduct.cechDifference_tmul, sub_self]

-- Multiplication contraction keeps the nonzero idempotent instead of adding coordinates.
example :
    TensorProduct.cechScalarAction ℤ Coeff ℤ
        (((1, 0) : Coeff) ⊗ₜ[ℤ] (((1, 0) : Coeff) ⊗ₜ[ℤ] (7 : ℤ))) =
      ((1, 0) : Coeff) ⊗ₜ[ℤ] (7 : ℤ) := by
  rw [TensorProduct.cechScalarAction_tmul]
  rfl

-- Two nonsymmetric coefficient pairs give different nonzero output coordinates.
example :
    coordinate (LinearMap.fst ℤ ℤ ℤ)
        (TensorProduct.cechScalarAction ℤ Coeff ℤ
          (((2, 3) : Coeff) ⊗ₜ[ℤ] (((5, 7) : Coeff) ⊗ₜ[ℤ] (2 : ℤ)))) = 20 ∧
      coordinate (LinearMap.snd ℤ ℤ ℤ)
        (TensorProduct.cechScalarAction ℤ Coeff ℤ
          (((2, 3) : Coeff) ⊗ₜ[ℤ] (((5, 7) : Coeff) ⊗ₜ[ℤ] (2 : ℤ)))) = 42 := by
  constructor <;> rw [TensorProduct.cechScalarAction_tmul] <;> norm_num [coordinate, LinearMap.comp_apply]

end CechBoundaryConsumer
