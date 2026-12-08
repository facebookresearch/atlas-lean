/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.ModuleFinitePowerFunctor
import all MathlibExtTest.CategoryTheory.Monoidal.Cartesian.ModuleFinitePowerFunctor

/-! The coordinate swap of the chosen square of the regular integer module is not a
power of a module endomorphism: its first output depends on the second input. -/

noncomputable section

open CategoryTheory

namespace ModuleFinitePowerFunctorNonfullTest

open ModuleObjCat.FinitePower
open ModuleFinitePowerFunctorTest (A Z terminalZ token)

attribute [local instance] PointwiseRingTest.typeRingObj

private abbrev square := powerFunctor Z terminalZ 2

private def swap : square.obj A ⟶ square.obj A :=
  moduleLift A Z terminalZ 2 (fun i ↦ projection A Z 2 (if i = 0 then 1 else 0))

private def firstInput : (power A Z 2).X := ((4 : ℤ), ((-7 : ℤ), token))
private def secondInput : (power A Z 2).X := ((4 : ℤ), ((11 : ℤ), token))

private def readFirst (f : square.obj A ⟶ square.obj A) (x : (power A Z 2).X) : ℤ :=
  (projection A Z 2 0).hom (f.hom x)

private def readSecond (f : square.obj A ⟶ square.obj A) (x : (power A Z 2).X) : ℤ :=
  (projection A Z 2 1).hom (f.hom x)

example : readFirst swap firstInput = -7 ∧ readSecond swap firstInput = 4 ∧
    readFirst swap secondInput = 11 ∧ readSecond swap secondInput = 4 :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem swap_not_power (f : A ⟶ A) : square.map f ≠ swap := by
  intro eq
  have same : readFirst (square.map f) firstInput = readFirst (square.map f) secondInput := by
    change f.hom (4 : ℤ) = f.hom (4 : ℤ)
    rfl
  rw [eq] at same
  exact (by decide : (-7 : ℤ) ≠ 11) same

example : ¬ square.Full := by
  intro full
  obtain ⟨f, image⟩ := full.map_surjective swap
  exact swap_not_power f image

end ModuleFinitePowerFunctorNonfullTest
