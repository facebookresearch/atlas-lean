/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ControlTheory.MonotoneTrajectoryBounds

open ControlTheory

private def doubledInput : Cslib.FLTS Nat Nat := ⟨fun x u => x + 2 * u⟩

private theorem doubledInput_mono : Monotone (fun p : Nat × Nat => doubledInput.tr p.1 p.2) := by
  intro p q h
  change p.1 + 2 * p.2 ≤ q.1 + 2 * q.2
  exact Nat.add_le_add h.1 (Nat.mul_le_mul_left 2 h.2)

private def low (_ : Nat) : Nat := 0
private def high (_ : Nat) : Nat := 1

example : IsLeast (boundedTrajectoryStates doubledInput 0 0 low high 1) 0 := by
  have value : trajectory doubledInput 0 low 1 = 0 := by
    rw [show (1 : Nat) = 0 + 1 from rfl, trajectory_succ, trajectory_zero]
    rfl
  have least := isLeast_boundedTrajectoryStates doubledInput doubledInput_mono
    (a := (0 : Nat)) (b := 0) le_rfl low high 1 (fun _ _ => Nat.zero_le _)
  rwa [value] at least

example : IsGreatest (boundedTrajectoryStates doubledInput 0 0 low high 1) 2 := by
  have value : trajectory doubledInput 0 high 1 = 2 := by
    rw [show (1 : Nat) = 0 + 1 from rfl, trajectory_succ, trajectory_zero]
    rfl
  rw [← value]
  exact isGreatest_boundedTrajectoryStates doubledInput doubledInput_mono le_rfl low high 1
    (fun _ _ => Nat.zero_le _)

-- The bounds are attained, but the state strictly between them is not reachable here.
example : (1 : Nat) ∉ boundedTrajectoryStates doubledInput 0 0 low high 1 := by
  rintro ⟨x, input, _, hx, _, hit⟩
  obtain rfl := Nat.eq_zero_of_le_zero hx
  rw [show (1 : Nat) = 0 + 1 from rfl, trajectory_succ, trajectory_zero] at hit
  change 0 + 2 * input 0 = 1 at hit
  omega
