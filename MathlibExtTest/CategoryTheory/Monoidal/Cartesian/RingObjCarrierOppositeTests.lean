/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.RingObjCarrierIso
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.Algebra.Ring.Opposite
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.Matrix.Basic

/-! Transpose identifies the matrix ring with its multiplicative opposite, not
with itself as a ring map. The lifted arrows retain transpose and the two ordered
products of independently supplied off-diagonal matrices. -/

noncomputable section

open CategoryTheory MulOpposite

namespace RingObjCarrierOppositeTests

private abbrev Mat := Matrix (Fin 2) (Fin 2) ℤ

attribute [local instance] PointwiseRingTest.typeRingObj

private abbrev R : RingObjCat Type := RingObjCat.mk (Mat : Type)
private abbrev S : RingObjCat Type := RingObjCat.mk (Matᵐᵒᵖ : Type)

private abbrev transpose := Matrix.transposeRingEquiv (Fin 2) ℤ

private def carrier : R.X ≅ S.X where
  hom := ↾fun a ↦ transpose a
  inv := ↾fun b ↦ transpose.symm b
  hom_inv_id := ConcreteCategory.ext_apply transpose.symm_apply_apply
  inv_hom_id := ConcreteCategory.ext_apply transpose.apply_symm_apply

private local instance : IsRingHom carrier.hom where
  zero_hom := ConcreteCategory.ext_apply fun _ ↦ map_zero transpose
  one_hom := ConcreteCategory.ext_apply fun _ ↦ map_one transpose
  add_hom := ConcreteCategory.ext_apply fun p ↦ map_add transpose p.1 p.2
  mul_hom := ConcreteCategory.ext_apply fun p ↦ map_mul transpose p.1 p.2

private def lifted : R ≅ S := RingObjCat.isoMk carrier

private abbrev upper : Mat := Matrix.single 0 1 2
private abbrev lower : Mat := Matrix.single 1 0 3
private abbrev opUpper : Matᵐᵒᵖ := op (Matrix.single 0 1 5 : Mat)
private abbrev opLower : Matᵐᵒᵖ := op (Matrix.single 1 0 (-7) : Mat)

-- Off-diagonal readings distinguish transpose from a carrier identity in each direction.
example : unop (lifted.hom.hom upper) 1 0 = 2 ∧
    unop (lifted.hom.hom upper) 0 1 = 0 ∧
    lifted.inv.hom opUpper 1 0 = 5 ∧ lifted.inv.hom opUpper 0 1 = 0 := by
  change upper 0 1 = 2 ∧ upper 1 0 = 0 ∧ unop opUpper 0 1 = 5 ∧ unop opUpper 1 0 = 0
  decide

-- Both orders read differently after mapping the actual products.
example : unop (lifted.hom.hom (upper * lower)) 0 0 = 6 ∧
    unop (lifted.hom.hom (lower * upper)) 0 0 = 0 ∧
    lifted.inv.hom (opUpper * opLower) 1 1 = -35 ∧
    lifted.inv.hom (opLower * opUpper) 1 1 = 0 := by
  change (upper * lower) 0 0 = 6 ∧ (lower * upper) 0 0 = 0 ∧
    (unop opLower * unop opUpper) 1 1 = -35 ∧ (unop opUpper * unop opLower) 1 1 = 0
  decide

-- Multiplying the two separate images uses the opposite order on the forward side,
-- and the original order on the inverse side.
example : unop (lifted.hom.hom upper * lifted.hom.hom lower) 0 0 = 6 ∧
    unop (lifted.hom.hom lower * lifted.hom.hom upper) 0 0 = 0 ∧
    (lifted.inv.hom opUpper * lifted.inv.hom opLower) 1 1 = -35 ∧
    (lifted.inv.hom opLower * lifted.inv.hom opUpper) 1 1 = 0 := by
  change (lower.transpose * upper.transpose) 0 0 = 6 ∧
    (upper.transpose * lower.transpose) 0 0 = 0 ∧
    ((unop opUpper).transpose * (unop opLower).transpose) 1 1 = -35 ∧
    ((unop opLower).transpose * (unop opUpper).transpose) 1 1 = 0
  decide

end RingObjCarrierOppositeTests
