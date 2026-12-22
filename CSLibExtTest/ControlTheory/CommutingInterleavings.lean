/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ControlTheory.CommutingInterleavings

open ControlTheory

private def addInput : Cslib.FLTS ℕ ℕ := ⟨fun x u => x + u⟩
private def scaleInput : Cslib.FLTS ℕ ℕ := ⟨fun x u => x * u⟩
private def leftFirst (n : ℕ) : Bool := n != 0
private def rightFirst (n : ℕ) : Bool := n == 0
private def left (n : ℕ) : ℕ := n + 2
private def right (n : ℕ) : ℕ := n + 3

-- Changing the order of the two streams preserves the state when their steps commute.
example : trajectory (interleavedSystem addInput addInput) 1
      (interleavedInputs leftFirst left right) 2 =
    trajectory (interleavedSystem addInput addInput) 1
      (interleavedInputs rightFirst left right) 2 := by
  apply trajectory_interleavedInputs_eq_of_counts
  · intro x a b
    change x + b + a = x + a + b
    exact Nat.add_right_comm x b a
  · rfl

-- A later left action uses the second left input, regardless of intervening right actions.
example : interleavedInputs (fun n => n % 2 == 1) left right 2 = Sum.inl 3 := rfl

-- The counts agree, but addition and scaling need not commute on the shared state.
example : trajectory (interleavedSystem addInput scaleInput) 1
      (interleavedInputs leftFirst left right) 2 ≠
    trajectory (interleavedSystem addInput scaleInput) 1
      (interleavedInputs rightFirst left right) 2 := by
  simp only [trajectory_succ, trajectory_zero, interleavedSystem]
  decide
