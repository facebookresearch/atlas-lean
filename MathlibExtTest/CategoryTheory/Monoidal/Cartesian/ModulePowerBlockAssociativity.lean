/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.CategoryTheory.Monoidal.Cartesian.ModulePowerBlockAssociativity
import all MathlibExt.CategoryTheory.Monoidal.Cartesian.ModulePowerBlockSplit
import all MathlibExt.CategoryTheory.Monoidal.Cartesian.ModuleFinitePower
import all MathlibExt.CategoryTheory.Monoidal.Cartesian.ModuleBinaryProduct
import all MathlibExtTest.CategoryTheory.Monoidal.Cartesian.ModuleFinitePower
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.Data.Fin.VecNotation

/-! The two native splitting routes are evaluated on ordered integer coordinates, with a
separate empty middle block carrying the original singleton subtype of `Bool`. -/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped RingObj

namespace ModulePowerBlockAssociativityTest

open ModuleObjCat ModuleObjCat.FinitePower
open ModuleFinitePowerTest (A Z terminalZ times)

attribute [local instance] PointwiseRingTest.typeRingObj

noncomputable section

local notation "P[" n "]" => power A Z n

private def leftRoute (l m n : ℕ) : P[(l + m) + n] ⟶ binaryProduct P[l] (binaryProduct P[m] P[n]) :=
  (blockSplitIso A Z terminalZ (l + m) n).hom ≫
    binaryProductLift (binaryProductFst P[l + m] P[n] ≫ (blockSplitIso A Z terminalZ l m).hom)
      (binaryProductSnd P[l + m] P[n]) ≫ binaryProductAssocHom P[l] P[m] P[n]

private def rightRoute (l m n : ℕ) :
    P[(l + m) + n] ⟶ binaryProduct P[l] (binaryProduct P[m] P[n]) :=
  moduleLift A Z terminalZ (l + (m + n))
      (fun i ↦ projection A Z ((l + m) + n) (Fin.cast (Nat.add_assoc l m n).symm i)) ≫
    (blockSplitIso A Z terminalZ l (m + n)).hom ≫
    binaryProductLift (binaryProductFst P[l] P[m + n])
      (binaryProductSnd P[l] P[m + n] ≫ (blockSplitIso A Z terminalZ m n).hom)

private def populatedInput : A ⟶ P[(1 + 2) + 1] :=
  moduleLift A Z terminalZ ((1 + 2) + 1) (fun i ↦ times (![7, -3, 11, 5] i))

private def populatedRead (r : P[(1 + 2) + 1] ⟶ binaryProduct P[1] (binaryProduct P[2] P[1])) :
    ℤ × ℤ × ℤ × ℤ :=
  let p := ((populatedInput ≫ r).hom) (2 : ℤ)
  (p.1.1, p.2.1.1, p.2.1.2.1, p.2.2.1)

example : populatedRead (leftRoute 1 2 1) = (14, -6, 22, 10) := by
  change ((7 : ℤ) * 2, (-3 : ℤ) * 2, (11 : ℤ) * 2, (5 : ℤ) * 2) = _
  decide

example : populatedRead (rightRoute 1 2 1) = (14, -6, 22, 10) := by
  change ((7 : ℤ) * 2, (-3 : ℤ) * 2, (11 : ℤ) * 2, (5 : ℤ) * 2) = _
  decide

private def emptyMiddleInput : A ⟶ P[(1 + 0) + 1] :=
  moduleLift A Z terminalZ ((1 + 0) + 1) (fun i ↦ times (![4, -7] i))

private def emptyMiddleRead (r : P[(1 + 0) + 1] ⟶ binaryProduct P[1] (binaryProduct Z P[1])) :
    ℤ × Bool × ℤ :=
  let p := ((emptyMiddleInput ≫ r).hom) (3 : ℤ)
  (p.1.1, p.2.1.val, p.2.2.1)

example : emptyMiddleRead (leftRoute 1 0 1) = (12, true, -21) := by
  change ((4 : ℤ) * 3, true, (-7 : ℤ) * 3) = _
  decide

example : emptyMiddleRead (rightRoute 1 0 1) = (12, true, -21) := by
  change ((4 : ℤ) * 3, true, (-7 : ℤ) * 3) = _
  decide

end

end ModulePowerBlockAssociativityTest
