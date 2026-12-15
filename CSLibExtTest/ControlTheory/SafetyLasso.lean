/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ControlTheory.SafetyLasso

open ControlTheory

private def copyInput : Cslib.FLTS Nat Nat := ⟨fun _ u => u⟩
private def input : Nat → Nat
  | 0 => 1
  | 1 => 2
  | 2 => 1
  | _ => 99

private theorem afterStep (u : Nat → Nat) (n : Nat) :
    trajectory copyInput 0 u (n + 1) = u n := trajectory_succ copyInput 0 u n

private theorem returns : trajectory copyInput 0 input (1 + 2) =
    trajectory copyInput 0 input 1 := by
  change trajectory copyInput 0 input (2 + 1) = trajectory copyInput 0 input (0 + 1)
  rw [afterStep, afterStep]
  rfl

-- States 1 and 2 form a cycle. The unused suffix of the original input would leave it.
example : trajectory copyInput 0 input 4 = 99 := afterStep input 3

example : trajectory copyInput 0 (input ∘ lassoIndex 1 2) 4 = 2 := by
  rw [trajectory_lasso copyInput 0 input 1 2 (by decide) returns]
  change trajectory copyInput 0 input (1 + 1) = 2
  exact afterStep input 1

example (n : Nat) :
    trajectory copyInput 0 (input ∘ lassoIndex 1 2) n < 3 ∧
      trajectory copyInput 0 (input ∘ lassoIndex 1 2) n ≠ (input ∘ lassoIndex 1 2) n := by
  apply safe_lasso_of_loop copyInput 0 input (· < 3) (· ≠ ·) 1 2 (by decide) returns _ n
  intro k hk
  have cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases cases with rfl | rfl | rfl
  · rw [trajectory_zero]; decide
  · rw [afterStep input 0]; decide
  · rw [afterStep input 1]; decide
