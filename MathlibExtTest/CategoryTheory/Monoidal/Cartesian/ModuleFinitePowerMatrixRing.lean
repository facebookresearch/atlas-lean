/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.ModuleFinitePowerMatrixRing
import all MathlibExt.CategoryTheory.Monoidal.Cartesian.ModuleFinitePowerMatrix
import all MathlibExt.CategoryTheory.Monoidal.Cartesian.ModuleFinitePower
import all MathlibExtTest.CategoryTheory.Monoidal.Cartesian.ModuleFinitePowerMatrix

/-!
For the native rank-one power over `M₂(ℤ)`, the sum of the two opposite off-diagonal
matrix units has both entries nonzero. Multiplying that sum by the first unit gives
opposite diagonal units in the two orders.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory
open scoped RingObj ModuleObj

namespace ModuleFinitePowerMatrixRingTest

open ModuleObjCat.FinitePower
open ModuleFinitePowerMatrixTest
  (S terminalS terminalS_carrier rankOne coefficient scalarMap readUnit)
attribute [local instance] PointwiseRingTest.typeRingObj

private abbrev E := (End rankOne)ᵐᵒᵖ
private abbrev upper : E := MulOpposite.op (End.of (scalarMap (coefficient 0 1)))
private abbrev lower : E := MulOpposite.op (End.of (scalarMap (coefficient 1 0)))
private def read (f : E) : S := readUnit (MulOpposite.unop f).asHom

example : read (upper + lower) 0 1 = 1 ∧ read (upper + lower) 1 0 = 1 ∧
    read (upper + lower) 0 0 = 0 := ⟨rfl, rfl, rfl⟩

example : read ((upper + lower) * upper) 0 0 = 0 ∧
    read ((upper + lower) * upper) 1 1 = 1 ∧
    read (upper * (upper + lower)) 0 0 = 1 ∧
    read (upper * (upper + lower)) 1 1 = 0 := ⟨rfl, rfl, rfl, rfl⟩

private abbrev comparison := endMatrixRingEquiv terminalS terminalS_carrier 1
private def matrixEntry (f : E) : S := comparison f 0 0 PUnit.unit

example : matrixEntry (upper + lower) 0 1 = 1 ∧ matrixEntry (upper + lower) 1 0 = 1 ∧
    matrixEntry ((upper + lower) * upper) 1 1 = 1 ∧
    matrixEntry (upper * (upper + lower)) 1 1 = 0 := ⟨rfl, rfl, rfl, rfl⟩

example : matrixEntry 0 0 0 = 0 ∧ matrixEntry 1 0 0 = 1 := ⟨rfl, rfl⟩

example : comparison (upper + lower) = comparison upper + comparison lower :=
  map_add comparison upper lower

example : comparison ((upper + lower) * upper) =
    (comparison upper + comparison lower) * comparison upper := by
  rw [map_mul, map_add]

end ModuleFinitePowerMatrixRingTest
