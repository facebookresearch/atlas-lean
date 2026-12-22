/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ControlTheory.StatefulFeedback

open ControlTheory

private def plusSystem : Cslib.FLTS Nat Nat := ⟨(· + ·)⟩

private def controller : StatefulController Bool Nat Nat where
  action m y := if m then y else 1
  advance _ y := decide (y = 2)

-- The first memory update sees 2, not the updated plant state 3.
example : feedbackStates plusSystem id controller 2 false 1 = (3, true) := by
  rw [show (1 : Nat) = 0 + 1 from rfl, feedbackStates_succ, feedbackStates_zero]
  rfl

example : feedbackStates plusSystem id controller 2 false 2 = (6, false) := by
  rw [show (2 : Nat) = 1 + 1 from rfl, feedbackStates_succ plusSystem id controller 2 false 1]
  rw [show (1 : Nat) = 0 + 1 from rfl, feedbackStates_succ plusSystem id controller 2 false 0,
    feedbackStates_zero]
  rfl

private def counted : StatefulController (Bool × Nat) Nat Nat where
  action m y := controller.action m.1 y
  advance m y := (controller.advance m.1 y, m.2 + 1)

-- Dropping an internal counter leaves the projected run and the emitted stream unchanged.
example : feedbackInputs plusSystem id counted 2 (false, 7) =
    feedbackInputs plusSystem id controller 2 false :=
  feedbackInputs_eq_of_memoryMap plusSystem id counted controller Prod.fst
    (fun _ _ => rfl) (fun _ _ => rfl) 2 (false, 7)
