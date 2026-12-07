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
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.Data.Fin.VecNotation

/-!
The populated blocks each have two coordinates, with different integer values. An empty
block has the original singleton subtype of `Bool` as its carrier, not `PUnit`.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped RingObj

namespace ModulePowerBlockSplitTest

open ModuleObjCat ModuleObjCat.FinitePower
open ModuleFinitePowerTest (A Z terminalZ times carrierTuple)

attribute [local instance] PointwiseRingTest.typeRingObj

noncomputable section

private abbrev two := power A Z 2
private abbrev four := power A Z (2 + 2)
private abbrev pair := binaryProduct two two
private abbrev splitting := blockSplitIso A Z terminalZ 2 2

private def fullInput : A ⟶ four :=
  moduleLift A Z terminalZ (2 + 2) (fun i ↦ times (![7, -3, 11, 5] i))

private def leftRead (i : Fin 2) : ℤ :=
  ((fullInput ≫ splitting.hom ≫ binaryProductFst two two ≫ projection A Z 2 i).hom) (2 : ℤ)

private def rightRead (j : Fin 2) : ℤ :=
  ((fullInput ≫ splitting.hom ≫ binaryProductSnd two two ≫ projection A Z 2 j).hom) (2 : ℤ)

example : (leftRead 0, leftRead 1, rightRead 0, rightRead 1) = (14, -6, 22, 10) := by
  change ((7 : ℤ) * 2, (-3 : ℤ) * 2, (11 : ℤ) * 2, (5 : ℤ) * 2) = _
  decide

private def blockInput : A ⟶ pair :=
  binaryProductLift (moduleLift A Z terminalZ 2 (fun i ↦ times (![3, -2] i)))
    (moduleLift A Z terminalZ 2 (fun j ↦ times (![5, 9] j)))

private def joinedRead (i : Fin (2 + 2)) : ℤ :=
  ((blockInput ≫ splitting.inv ≫ projection A Z (2 + 2) i).hom) (4 : ℤ)

example : (joinedRead (Fin.castAdd 2 (0 : Fin 2)), joinedRead (Fin.castAdd 2 (1 : Fin 2)),
    joinedRead (Fin.natAdd 2 (0 : Fin 2)), joinedRead (Fin.natAdd 2 (1 : Fin 2))) =
      (12, -8, 20, 36) := by
  change ((3 : ℤ) * 4, (-2 : ℤ) * 4, (5 : ℤ) * 4, (9 : ℤ) * 4) = _
  decide

private abbrev withEmpty := blockSplitIso A Z terminalZ 0 2

example : ((withEmpty.hom ≫ binaryProductFst Z two).hom (carrierTuple true)).val = true := rfl

example : ((withEmpty.hom ≫ binaryProductSnd Z two ≫ projection A Z 2 1).hom
    (carrierTuple true)) = (-7 : ℤ) := rfl

private def emptyAndPopulated : A ⟶ binaryProduct Z two :=
  binaryProductLift (moduleLift A Z terminalZ 0 Fin.elim0)
    (moduleLift A Z terminalZ 2 (fun j ↦ times (![6, -5] j)))

example : ((emptyAndPopulated ≫ withEmpty.inv ≫ projection A Z (0 + 2) (Fin.natAdd 0 0)).hom
      (2 : ℤ),
    (emptyAndPopulated ≫ withEmpty.inv ≫ projection A Z (0 + 2) (Fin.natAdd 0 1)).hom
      (2 : ℤ)) = ((12 : ℤ), (-10 : ℤ)) := by
  change ((6 : ℤ) * 2, (-5 : ℤ) * 2) = _
  decide

end

end ModulePowerBlockSplitTest
