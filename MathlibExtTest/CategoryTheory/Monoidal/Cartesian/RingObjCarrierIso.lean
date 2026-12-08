/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.RingObjCarrierIso
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Reindex

/-! A three-cycle of matrix indices has distinct forward and inverse effects. The lifted
arrows retain those effects on both orders of multiplication of the off-diagonal units. -/

noncomputable section

open CategoryTheory

namespace RingObjCarrierIsoTests

private abbrev A := Matrix (Fin 3) (Fin 3) ℤ

attribute [local instance] PointwiseRingTest.typeRingObj

private abbrev R : RingObjCat Type := RingObjCat.mk (A : Type)

private def indexCycle : Equiv.Perm (Fin 3) :=
  (Equiv.swap 0 1).trans (Equiv.swap 1 2)

private def conjugate : A ≃+* A := Matrix.reindexRingEquiv ℤ indexCycle

private def carrierIso : (A : Type) ≅ (A : Type) where
  hom := ↾fun a ↦ conjugate a
  inv := ↾fun a ↦ conjugate.symm a
  hom_inv_id := ConcreteCategory.ext_apply conjugate.symm_apply_apply
  inv_hom_id := ConcreteCategory.ext_apply conjugate.apply_symm_apply

private local instance : IsRingHom carrierIso.hom where
  zero_hom := ConcreteCategory.ext_apply fun _ ↦ map_zero conjugate
  one_hom := ConcreteCategory.ext_apply fun _ ↦ map_one conjugate
  add_hom := ConcreteCategory.ext_apply fun p ↦ map_add conjugate p.1 p.2
  mul_hom := ConcreteCategory.ext_apply fun p ↦ map_mul conjugate p.1 p.2

private def ringIso : R ≅ R := RingObjCat.isoMk carrierIso

private abbrev E01 : A := Matrix.single 0 1 1
private abbrev E10 : A := Matrix.single 1 0 1

private theorem prod01 : E01 * E10 = (Matrix.single 0 0 1 : A) := by
  rw [Matrix.single_mul_single_same, one_mul]

private theorem prod10 : E10 * E01 = (Matrix.single 1 1 1 : A) := by
  rw [Matrix.single_mul_single_same, one_mul]

example : ringIso.hom.hom (E01 * E10) 2 2 = 1 ∧
    ringIso.hom.hom (E10 * E01) 2 2 = 0 := by
  change (E01 * E10) 0 0 = 1 ∧ (E10 * E01) 0 0 = 0
  rw [prod01, prod10]
  decide

example : ringIso.inv.hom (E01 * E10) 1 1 = 1 ∧
    ringIso.inv.hom (E10 * E01) 1 1 = 0 := by
  change (E01 * E10) 0 0 = 1 ∧ (E10 * E01) 0 0 = 0
  rw [prod01, prod10]
  decide

example : ringIso.hom.hom (E01 * E10) 1 1 ≠ ringIso.inv.hom (E01 * E10) 1 1 := by
  change (E01 * E10) 2 2 ≠ (E01 * E10) 0 0
  rw [prod01]
  decide

private def original : R ⟶ R := { hom := carrierIso.hom }

example : IsIso original := by
  let : (RingObjCat.forget Type).ReflectsIsomorphisms := RingObjCat.forget_reflectsIsomorphisms
  let : IsIso ((RingObjCat.forget Type).map original) := carrierIso.isIso_hom
  exact isIso_of_reflects_iso original (RingObjCat.forget Type)

end RingObjCarrierIsoTests
