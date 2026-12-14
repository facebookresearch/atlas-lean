/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ControlTheory.TimeVaryingCoordinates

open ControlTheory

private def translate (a : Int) : Int ≃ Int where
  toFun x := x + a
  invFun x := x - a
  left_inv x := by
    change x + a - a = x
    omega
  right_inv x := by
    change x - a + a = x
    omega

private def moving (n : Nat) : Int ≃ Int := translate (3 * (n : Int))
private def addInput : Cslib.FLTS Int Int := ⟨(· + ·)⟩

-- Decode 13 in the coordinates at time 1; encode the result in the coordinates at time 2.
example : movingCoordinatesUpdate (fun _ => addInput.tr) moving 1 13 2 = 18 := rfl

-- In moving coordinates the constant input 2 makes the represented state grow by 5.
example : (fun n : Nat => 10 + 5 * (n : Int)) =
    fun n => moving n (trajectory addInput 10 (fun _ => 2) n) := by
  apply (movingCoordinates_trajectory_iff addInput moving 10 (fun _ => 2) _).mp
  refine ⟨rfl, ?_⟩
  intro n
  change 10 + 5 * ((n + 1 : Nat) : Int) =
    (10 + 5 * (n : Int) - 3 * (n : Int) + 2) + 3 * ((n + 1 : Nat) : Int)
  omega
