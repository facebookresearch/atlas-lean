/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.CategoryTheory.Monoidal.Cartesian.ModulePowerBlockSplit
import all MathlibExt.CategoryTheory.Monoidal.Cartesian.ModuleFinitePower
import all MathlibExt.CategoryTheory.Monoidal.Cartesian.ModuleBinaryProduct
import all MathlibExtTest.CategoryTheory.Monoidal.Cartesian.ModuleFinitePower
import Mathlib.Data.Fin.VecNotation

/-! When the last block is empty, the forward split keeps the populated coordinates on the
left and the chosen terminal module on the right. The inverse appends the supplied first
block to the empty block without shifting any coordinate. -/

open CategoryTheory
open scoped RingObj

namespace ModulePowerBlockSplitLastEmptyTests

open ModuleObjCat ModuleObjCat.FinitePower
open ModuleFinitePowerTest (A Z terminalZ times)

attribute [local instance] PointwiseRingTest.typeRingObj

noncomputable section

private abbrev three := power A Z 3
private abbrev split := blockSplitIso A Z terminalZ 3 0

private def full : Bool ⟶ (power A Z (3 + 0)).X :=
  carrierLift A Z terminalZ (3 + 0) fun i ↦
    ↾fun b ↦ (if b then (![4, -6, 9] : Fin 3 → ℤ) else ![-2, 5, 11]) i

private def leftRead (b : Bool) (i : Fin 3) : ℤ :=
  (full ≫ (split.hom ≫ binaryProductFst three Z ≫ projection A Z 3 i).hom) b

example : (leftRead true 0, leftRead true 1, leftRead true 2) = (4, -6, 9) ∧
    (leftRead false 0, leftRead false 1, leftRead false 2) = (-2, 5, 11) := ⟨rfl, rfl⟩

example : ((full ≫ (split.hom ≫ binaryProductSnd three Z).hom) true).val = true := rfl

private def pair : A ⟶ binaryProduct three Z :=
  binaryProductLift (moduleLift A Z terminalZ 3 fun i ↦ times (![4, -7, 9] i))
    (moduleLift A Z terminalZ 0 Fin.elim0)

private def joinedRead (i : Fin 3) : ℤ :=
  ((pair ≫ split.inv ≫ projection A Z (3 + 0) (Fin.castAdd 0 i)).hom) (3 : ℤ)

example : (joinedRead 0, joinedRead 1, joinedRead 2) = (12, -21, 27) := by
  change ((4 : ℤ) * 3, (-7 : ℤ) * 3, (9 : ℤ) * 3) = _
  decide

example : (((pair ≫ split.inv).hom (3 : ℤ)).2.2.2).val = true := rfl

end

end ModulePowerBlockSplitLastEmptyTests
