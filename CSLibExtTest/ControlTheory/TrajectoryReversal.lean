/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ControlTheory.TrajectoryReversal

open ControlTheory

private def forward : Cslib.FLTS Int Bool := ⟨fun x u => if u then -x else x + 1⟩
private def backward : Cslib.FLTS Int Bool := ⟨fun x u => if u then -x else x - 1⟩
private def inputs (n : Nat) : Bool := n == 1

private theorem undo (x : Int) (u : Bool) : backward.tr (forward.tr x u) u = x := by
  cases u <;> simp [forward, backward]

private theorem redo (x : Int) (u : Bool) : forward.tr (backward.tr x u) u = x := by
  cases u <;> simp [forward, backward]

-- The forward order is increment, then negate; the reversed order is negate, then decrement.
private theorem endValue : trajectory forward 1 inputs 2 = -2 := by
  simp only [trajectory_succ, trajectory_zero]
  rfl

example : trajectory backward (-2) (reversePrefixInputs inputs 2) 1 = 2 := by
  rw [← endValue, trajectory_reversePrefix forward backward undo 1 inputs 2 (by decide : 1 ≤ 2)]
  rw [show 2 - 1 = 1 from rfl, trajectory_succ, trajectory_zero]
  rfl

example : ∃ input : Nat → Bool, trajectory backward (-2) input 2 = 1 :=
  (exists_trajectory_reverse_iff forward backward undo redo 1 (-2) 2).mp ⟨inputs, endValue⟩

-- Padding does not impose any condition on the time-zero trajectory.
example (x : Int) :
    trajectory backward (trajectory forward x inputs 0) (reversePrefixInputs inputs 0) 0 = x := by
  simp only [trajectory_zero]
