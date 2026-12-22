/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ControlTheory.TrajectoryRestart

open ControlTheory

private def addSystem : Cslib.FLTS ℕ ℕ := ⟨(· + ·)⟩

private def ramp (n : ℕ) : ℕ := n + 1

-- Restart after consuming the first input; the next two inputs are 2 and 3.
example : trajectory addSystem (trajectory addSystem 5 ramp 1) (fun n => ramp (1 + n)) 2 = 11 := by
  have h : trajectory addSystem 5 ramp 3 = 11 := by
    rw [trajectory_succ addSystem 5 ramp 2, trajectory_succ addSystem 5 ramp 1,
      trajectory_succ addSystem 5 ramp 0, trajectory_zero]
    rfl
  exact (congrFun (trajectory_restart addSystem 5 ramp 1) 2).symm.trans h

-- Changing the input at index 3 and later does not change the state at time 3.
example : trajectory addSystem 5 (fun k => if k < 3 then k else 99) 3 =
    trajectory addSystem 5 (fun k => k) 3 := by
  apply trajectory_eq_of_input_eq_before
  intro k hk
  simp [hk]
