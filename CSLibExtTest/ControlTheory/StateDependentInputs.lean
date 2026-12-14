/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ControlTheory.StateDependentInputs

open ControlTheory

private def readInput : Cslib.FLTS Bool Bool := ⟨fun _ u => u⟩

private def flipLabel : Bool ≃ Bool where
  toFun := Bool.not
  invFun := Bool.not
  left_inv b := by cases b <;> rfl
  right_inv b := by cases b <;> rfl

private def labels (state : Bool) : Bool ≃ Bool :=
  if state then flipLabel else Equiv.refl Bool

-- The original constant true stream needs different labels at its first two steps.
example : encodeInputStream readInput labels false (fun _ => true) 0 = true ∧
    encodeInputStream readInput labels false (fun _ => true) 1 = false := by
  constructor
  · rw [encodeInputStream, trajectory_zero]
    rfl
  · rw [encodeInputStream, trajectory_succ, trajectory_zero]
    rfl

-- Using the encoded stream, rather than leaving the inputs unchanged, preserves the run.
example : trajectory (relabelInputs readInput labels) false
      (encodeInputStream readInput labels false (fun _ => true)) 2 = true ∧
    trajectory (relabelInputs readInput labels) false (fun _ => true) 2 = false := by
  constructor
  · rw [trajectory_encodeInputStream, trajectory_succ, trajectory_succ, trajectory_zero]
    rfl
  · rw [trajectory_succ, trajectory_succ, trajectory_zero]
    rfl

example (input : ℕ → Bool) :
    encodeInputStream readInput labels false (decodeInputStream readInput labels false input) =
      input :=
  (inputStreamRelabelEquiv readInput labels false).right_inv input
