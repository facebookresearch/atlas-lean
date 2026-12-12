/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.CategoryTheory.Monoidal.Cartesian.ModuleBinaryProduct
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing

/-!
The pairing of the two linear maps `x ↦ 2x` and `x ↦ -3x` has distinct coordinates.
The chosen product carrier is the ordinary pair type, with its componentwise operations.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped AddMonObj MonObj RingObj ModuleObj

namespace ModuleBinaryProductTest

attribute [local instance] PointwiseRingTest.typeRingObj

private abbrev A := ModuleObjCat.regular (C := Type) ℤ
private abbrev B := ModuleObjCat.binaryProduct A A

private def times (k : ℤ) : A ⟶ A :=
  ModuleObjCat.Hom.ofPointLaws (↾fun x : ℤ ↦ k * x)
    (fun x y ↦ ConcreteCategory.hom_ext _ _ fun t ↦ mul_add k (x t) (y t))
    (fun a x ↦ ConcreteCategory.hom_ext _ _ fun t ↦ mul_left_comm k (a t) (x t))

private def data : BinaryFan A A := BinaryFan.mk (times 2) (times (-3))

private def paired : A ⟶ B := (ModuleObjCat.binaryProductIsLimit A A).lift data

example : paired.hom (4 : ℤ) = ((8, -12) : ℤ × ℤ) := by
  change ((2 : ℤ) * 4, (-3 : ℤ) * 4) = (8, -12)
  decide

example : (ModuleObjCat.binaryProductFst A A).hom (paired.hom (4 : ℤ)) = (8 : ℤ) ∧
    (ModuleObjCat.binaryProductSnd A A).hom (paired.hom (4 : ℤ)) = (-12 : ℤ) := by
  change (2 : ℤ) * 4 = 8 ∧ (-3 : ℤ) * 4 = -12
  decide

example : AddMonObj.add (X := B.X) (paired.hom (4 : ℤ), ((5, 7) : ℤ × ℤ)) = ((13, -5) : ℤ × ℤ) := by
  change ((2 : ℤ) * 4 + 5, (-3 : ℤ) * 4 + 7) = (13, -5)
  decide

example : ModObj.smul (M := ℤ) (X := B.X) (3, paired.hom (4 : ℤ)) = ((24, -36) : ℤ × ℤ) := by
  change ((3 : ℤ) * (2 * 4), (3 : ℤ) * (-3 * 4)) = (24, -36)
  decide

example : paired ≫ ModuleObjCat.binaryProductFst A A = times 2 :=
  (ModuleObjCat.binaryProductIsLimit A A).fac data ⟨WalkingPair.left⟩

example : paired ≫ ModuleObjCat.binaryProductSnd A A = times (-3) :=
  (ModuleObjCat.binaryProductIsLimit A A).fac data ⟨WalkingPair.right⟩

end ModuleBinaryProductTest
