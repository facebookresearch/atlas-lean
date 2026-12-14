/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ControlTheory.ClockAugmentation

open ControlTheory

private def alternate (t x : ℕ) : ℕ := if t % 2 = 0 then x + 1 else 2 * x

-- The state is incremented at clock two, then doubled at clock three.
example : trajectory (clocked alternate) (2, 3) (fun _ => ()) 2 = (4, 8) := by
  rw [trajectory_succ, trajectory_succ, trajectory_zero, clocked_tr, clocked_tr]
  rfl

private def decimal : Cslib.FLTS ℕ ℕ := ⟨fun x u => 10 * x + u⟩

-- Starting the clock at two consumes schedule entries 2 and 3, not entries 0 and 1.
example : trajectory (clocked (fun t x => decimal.tr x t)) (2, 0) (fun _ => ()) 2 = (4, 23) := by
  have h := congrFun (trajectory_clocked_of_input decimal id 2 0) 2
  refine h.trans ?_
  rw [trajectory_succ, trajectory_succ, trajectory_zero]
  rfl
