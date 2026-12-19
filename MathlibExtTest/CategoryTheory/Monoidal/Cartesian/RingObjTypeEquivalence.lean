/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.CategoryTheory.Monoidal.Cartesian.RingObjTypeEquivalence
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Data.ZMod.Basic

/-!
The matrix units in `M₂(ℤ/4ℤ)` distinguish both orders of multiplication. The index swap acts
on the original matrices and on the independently supplied internal ring of matrices.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped RingObj

namespace RingObjTypeEquivalenceTest

private abbrev M := Matrix (Fin 2) (Fin 2) (ZMod 4)

private abbrev A : RingCat := RingCat.of M

private abbrev E01 : M := Matrix.single 0 1 1
private abbrev E10 : M := Matrix.single 1 0 1

private def swapIndices : M ≃+* M := Matrix.reindexRingEquiv (ZMod 4) (Equiv.swap 0 1)

private def ordinarySwap : A ⟶ A := RingCat.ofHom swapIndices.toRingHom

private def internalMatrices : RingObjCat Type where
  X := M
  ringObj := PointwiseRingTest.typeRingObj M

private def internalSwap : internalMatrices ⟶ internalMatrices where
  hom := ↾swapIndices
  isRingHom := IsRingHom.ofPointLaws _
    (fun _ ↦ ConcreteCategory.ext_apply fun _ ↦ map_one swapIndices)
    (fun a b ↦ ConcreteCategory.ext_apply fun t ↦
      map_mul swapIndices (show M from a t) (show M from b t))
    (fun a b ↦ ConcreteCategory.ext_apply fun t ↦
      map_add swapIndices (show M from a t) (show M from b t))

private abbrev e := ringCatEquivRingObjType.{0}

private abbrev x : 𝟙_ Type ⟶ (e.functor.obj A).X := ↾fun _ ↦ E01
private abbrev y : 𝟙_ Type ⟶ (e.functor.obj A).X := ↾fun _ ↦ E10

private theorem e01e10 : E01 * E10 = (Matrix.single 0 0 1 : M) := by
  rw [Matrix.single_mul_single_same, one_mul]

private theorem e10e01 : E10 * E01 = (Matrix.single 1 1 1 : M) := by
  rw [Matrix.single_mul_single_same, one_mul]

example : (x * y) PUnit.unit 0 0 = 1 ∧ (y * x) PUnit.unit 0 0 = 0 := by
  change (E01 * E10) 0 0 = 1 ∧ (E10 * E01) 0 0 = 0
  rw [e01e10, e10e01]
  decide

example :
    (e.functor.map ordinarySwap).hom ((x * y) PUnit.unit) 0 0 = 0 ∧
      (e.functor.map ordinarySwap).hom ((y * x) PUnit.unit) 0 0 = 1 := by
  change (E01 * E10) 1 1 = 0 ∧ (E10 * E01) 1 1 = 1
  rw [e01e10, e10e01]
  decide

private abbrev a : e.inverse.obj internalMatrices := ↾fun _ ↦ E01
private abbrev b : e.inverse.obj internalMatrices := ↾fun _ ↦ E10

private abbrev atUnit (f : 𝟙_ Type ⟶ M) : M := f PUnit.unit

example : atUnit (a * b) 0 0 = 1 ∧ atUnit (b * a) 0 0 = 0 := by
  change (E01 * E10) 0 0 = 1 ∧ (E10 * E01) 0 0 = 0
  rw [e01e10, e10e01]
  decide

example :
    atUnit ((e.inverse.map internalSwap).hom (a * b)) 0 0 = 0 ∧
      atUnit ((e.inverse.map internalSwap).hom (b * a)) 0 0 = 1 := by
  change (E01 * E10) 1 1 = 0 ∧ (E10 * E01) 1 1 = 1
  rw [e01e10, e10e01]
  decide

example :
    atUnit ((e.unitIso.app A).hom.hom (E01 * E10)) 0 0 = 1 ∧
      (e.unitIso.app A).inv.hom (e.unitIso.hom.app A (E10 * E01)) 1 1 = 1 := by
  change (E01 * E10) 0 0 = 1 ∧ (E10 * E01) 1 1 = 1
  rw [e01e10, e10e01]
  decide

example :
    (e.counitIso.app internalMatrices).hom.hom (e.inverse.map internalSwap (a * b)) 1 1 = 1 ∧
      atUnit ((e.counitIso.app internalMatrices).inv.hom (E10 * E01)) 0 0 = 0 := by
  change (E01 * E10) 0 0 = 1 ∧ (E10 * E01) 0 0 = 0
  rw [e01e10, e10e01]
  decide

example :
    (ringCatEquivRingObjTypeForget.hom.app A ((e.functor.map ordinarySwap).hom E01)) 1 0 = 1 ∧
      ((forget RingCat).map ordinarySwap
        (ringCatEquivRingObjTypeForget.hom.app A E01)) 1 0 = 1 := by
  change E01 0 1 = 1 ∧ E01 0 1 = 1
  decide

end RingObjTypeEquivalenceTest
