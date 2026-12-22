/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ControlTheory.StutteringTrajectories

open ControlTheory

private def decimal : Cslib.FLTS ℕ ℕ := ⟨fun x digit => 10 * x + digit⟩
private def oddStep (n : ℕ) : Bool := n % 2 == 1

-- Steps 1 and 3 consume digits 2 and 3, not the digits indexed by those scheduled times.
example : trajectory (idleSystem decimal) 0 (scheduledInputs oddStep (fun n => n + 2)) 5 =
    23 := by
  rw [trajectory_scheduledInputs]
  change trajectory decimal 0 (fun n => n + 2) 2 = 23
  simp only [trajectory_succ, trajectory_zero]
  rfl

-- An idle step between two active steps repeats the preceding observation.
example : observations (idleSystem decimal) id 0 (scheduledInputs oddStep (fun n => n + 2)) 3 =
    2 := by
  rw [observations_scheduledInputs, observations_apply]
  change trajectory decimal 0 (fun n => n + 2) 1 = 2
  simp only [trajectory_succ, trajectory_zero]
  rfl

-- A later count certifies that the schedule already visited a smaller one.
example : ∃ n ≤ 7, activeStepCount oddStep n = 2 :=
  exists_activeStepCount_eq_of_le oddStep 7 2 (by decide)

-- Constant idling can hide a positive-time observation of the original run.
example : (∀ n, trajectory (idleSystem decimal) 0
      (scheduledInputs (fun _ => false) (fun k => k + 2)) n = 0) ∧
    trajectory decimal 0 (fun k => k + 2) 1 ≠ 0 := by
  constructor
  · intro n
    exact trajectory_idle decimal 0 n
  · simp only [trajectory_succ, trajectory_zero]
    decide

private def noInputs : Cslib.FLTS ℕ Empty := ⟨fun _ u => nomatch u⟩

example (n : ℕ) : trajectory (idleSystem noInputs) 7 (fun _ => none) n = 7 :=
  trajectory_idle noInputs 7 n
