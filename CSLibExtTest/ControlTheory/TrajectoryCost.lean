/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ControlTheory.TrajectoryCost

open ControlTheory

private def advance : Cslib.FLTS ℕ ℕ := ⟨fun x u => x + u⟩
private def charge (x u : ℕ) : ℕ := x * u
private def inputs (n : ℕ) : ℕ := n + 1

-- The costs are 2 × 1 and 3 × 2: each uses the state before its update.
example : trajectory (costSystem advance charge) (2, 7) inputs 2 = (5, 15) := by
  rw [trajectory_costSystem]
  simp only [totalTransitionCost, trajectory_succ, trajectory_zero]
  rfl

-- The suffix starts from state 3 and uses input 2, not the original first input.
example : totalTransitionCost advance charge 2 inputs 2 = 2 + 6 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, totalTransitionCost_add]
  simp only [totalTransitionCost, trajectory_succ, trajectory_zero]
  rfl

-- With zero original cost, the only contribution is the change in the potential.
example (x n : ℕ) (input : ℕ → ℕ) :
    totalTransitionCost advance (fun y u => Int.ofNat (advance.tr y u) - Int.ofNat y) x input n =
      Int.ofNat (trajectory advance x input n) - Int.ofNat x := by
  have hz (k : ℕ) : totalTransitionCost advance (fun _ _ => (0 : ℤ)) x input k = 0 := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [totalTransitionCost, ih, add_zero]
  simpa only [zero_add, hz] using
    totalTransitionCost_potential advance (fun _ _ => (0 : ℤ)) Int.ofNat x input n
