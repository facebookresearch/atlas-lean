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

open ModuleFinitePowerMatrixTest (regularS token globalS entry)

private abbrev square := power regularS terminalS 2
private abbrev squareComparison := endMatrixRingEquiv terminalS terminalS_carrier 2
private abbrev squareEnd := (End square)ᵐᵒᵖ

private def postMultiply (c : S) : regularS ⟶ regularS :=
  ModuleObjCat.Hom.ofPointLaws (↾fun x : S ↦ x * c)
    (fun x y ↦ ConcreteCategory.hom_ext _ _ fun t ↦
      add_mul (show S from x t) (show S from y t) c)
    (fun a x ↦ ConcreteCategory.hom_ext _ _ fun t ↦
      mul_assoc (show S from a t) (show S from x t) c)

private abbrev π₀ := projection regularS terminalS 2 0
private abbrev π₁ := projection regularS terminalS 2 1

private def upperSquare : squareEnd := MulOpposite.op (End.of
  (moduleLift regularS terminalS terminalS_carrier 2
    (Fin.cases π₀ (fun _ ↦ π₁ + π₀ ≫ postMultiply (entry 0 1)))))

private def lowerSquare : squareEnd := MulOpposite.op (End.of
  (moduleLift regularS terminalS terminalS_carrier 2
    (Fin.cases (π₀ + π₁ ≫ postMultiply (entry 1 0)) (fun _ ↦ π₁))))

private def readEntry (m : Matrix (Fin 2) (Fin 2) globalS) (r i : Fin 2) : ℤ :=
  (m r r PUnit.unit) i i

-- The shears were supplied as linear maps, not reconstructed from matrices.
example : readEntry (squareComparison (upperSquare * lowerSquare)) 0 0 = 2 ∧
    readEntry (squareComparison (lowerSquare * upperSquare)) 0 0 = 1 ∧
    readEntry (squareComparison (upperSquare * lowerSquare)) 1 1 = 1 ∧
    readEntry (squareComparison (lowerSquare * upperSquare)) 1 1 = 2 ∧
    readEntry (squareComparison upperSquare * squareComparison lowerSquare) 0 0 = 2 ∧
    readEntry (squareComparison lowerSquare * squareComparison upperSquare) 1 1 = 2 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

-- Independent row matrices use the opposite scalar units, scaled by two and three.
private def matrixUpper : Matrix (Fin 2) (Fin 2) globalS :=
  Matrix.of fun i j ↦ ↾fun _ ↦ if i = j then 1 else if i = 0 then 2 • entry 1 0 else 0

private def matrixLower : Matrix (Fin 2) (Fin 2) globalS :=
  Matrix.of fun i j ↦ ↾fun _ ↦ if i = j then 1 else if i = 1 then 3 • entry 0 1 else 0

private def readSquare (f : squareEnd) (row i : Fin 2) : ℤ :=
  let x : square.X := if row = 0 then ((1 : S), (0 : S), token) else ((0 : S), (1 : S), token)
  (regularCoordinate terminalS 2 row ((MulOpposite.unop f).asHom.hom x)) i i

example : readSquare (squareComparison.symm (matrixUpper * matrixLower)) 0 1 = 7 ∧
    readSquare (squareComparison.symm (matrixLower * matrixUpper)) 0 1 = 1 ∧
    readSquare (squareComparison.symm (matrixUpper * matrixLower)) 1 0 = 1 ∧
    readSquare (squareComparison.symm (matrixLower * matrixUpper)) 1 0 = 7 ∧
    readSquare (squareComparison.symm matrixUpper * squareComparison.symm matrixLower) 0 1 = 7 ∧
    readSquare (squareComparison.symm matrixLower * squareComparison.symm matrixUpper) 1 0 = 7 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end ModuleFinitePowerMatrixRingTest
