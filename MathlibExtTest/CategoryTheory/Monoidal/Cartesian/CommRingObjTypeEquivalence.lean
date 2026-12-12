/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.CategoryTheory.Monoidal.Cartesian.CommRingObjTypeEquivalence
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.Data.ZMod.Basic

/-! The two functors read actual reductions of rings and of independently supplied ring objects. -/

noncomputable section

open CategoryTheory MonoidalCategory Opposite
open scoped RingObj CommRingObj

namespace CommRingObjTypeEquivalenceTests

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev ordinary (n : ℕ) := CommRingCat.of (ZMod n)
private abbrev internal (n : ℕ) : CommRingObjCat Type := CommRingObjCat.mk (ZMod n)
private abbrev e := commRingCatEquivCommRingObjType.{0}

private abbrev reduction : ZMod 8 →+* ZMod 4 := ZMod.castHom (by decide : 4 ∣ 8) _
private abbrev reduction16 : ZMod 16 →+* ZMod 8 := ZMod.castHom (by decide : 8 ∣ 16) _
private abbrev f : ordinary 8 ⟶ ordinary 4 := CommRingCat.ofHom reduction
private abbrev g : ordinary 16 ⟶ ordinary 8 := CommRingCat.ofHom reduction16

private def supplied : internal 8 ⟶ internal 4 where
  hom := ↾fun x ↦ reduction x
  isRingHom :=
    { zero_hom := ConcreteCategory.hom_ext _ _ fun _ ↦ reduction.map_zero
      one_hom := ConcreteCategory.hom_ext _ _ fun _ ↦ reduction.map_one
      add_hom := ConcreteCategory.hom_ext _ _ fun p ↦ reduction.map_add p.1 p.2
      mul_hom := ConcreteCategory.hom_ext _ _ fun p ↦ reduction.map_mul p.1 p.2 }

private def point (n : ℕ) (x : ZMod n) : e.inverse.obj (internal n) := ↾fun _ ↦ x

private def readGlobal {R : CommRingObjCat Type} (p : e.inverse.obj R) : R.X :=
  let stage : 𝟙_ Type ⟶ R.X := p
  stage PUnit.unit

private def readOrdinaryGlobal {n : ℕ} (p : e.inverse.obj (e.functor.obj (ordinary n))) : ZMod n :=
  let stage : 𝟙_ Type ⟶ ZMod n := p
  stage PUnit.unit

example : (e.functor.map f).hom (6 : ZMod 8) = (2 : ZMod 4) := by
  change reduction 6 = 2
  decide

private def forwardPoint (x : ZMod 8) : 𝟙_ Type ⟶ (e.functor.obj (ordinary 8)).X :=
  ↾fun _ ↦ x

example : (forwardPoint 2 * forwardPoint 3) PUnit.unit = (6 : ZMod 8) ∧
    ((forwardPoint 2 * forwardPoint 3) ≫ (e.functor.map f).hom) PUnit.unit = (2 : ZMod 4) := by
  change (2 * 3 : ZMod 8) = 6 ∧ reduction (2 * 3) = 2
  decide

example : readGlobal (point 8 2 * point 8 3) = (6 : ZMod 8) ∧
    readGlobal ((e.inverse.map supplied) (point 8 2 * point 8 3)) = (2 : ZMod 4) ∧
    readGlobal ((e.inverse.map supplied) (point 8 2 + point 8 3)) = (1 : ZMod 4) := by
  change (2 * 3 : ZMod 8) = 6 ∧ reduction (2 * 3) = 2 ∧ reduction (2 + 3) = 1
  decide

-- Evaluate both compositions on the actual carrier, not by functoriality.
private abbrev forgetComparison := commRingCatEquivCommRingObjTypeForget.{0}

example : (((e.functor.map g).hom ≫ (e.functor.map f).hom) ≫
      (forgetComparison.app (ordinary 4)).hom) (14 : ZMod 16) = (2 : ZMod 4) ∧
    ((forgetComparison.app (ordinary 16)).hom ≫ (forget CommRingCat).map (g ≫ f))
      (14 : ZMod 16) = (2 : ZMod 4) := by
  change reduction (reduction16 14) = 2 ∧ reduction (reduction16 14) = 2
  decide

example : readOrdinaryGlobal ((e.unitIso.app (ordinary 8)).hom (6 : ZMod 8)) = 6 := by
  change (6 : ZMod 8) = 6
  decide

example : (e.counitIso.app (internal 8)).hom.hom (point 8 5) = (5 : ZMod 8) ∧
    readGlobal ((e.counitIso.app (internal 8)).inv.hom (3 : ZMod 8)) = 3 := by
  change (5 : ZMod 8) = 5 ∧ (3 : ZMod 8) = 3
  decide

end CommRingObjTypeEquivalenceTests
