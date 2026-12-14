/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ControlTheory.TrajectoryAgreement

open ControlTheory

private def conditional : Cslib.FLTS Bool Bool := ⟨fun x u => !x && u⟩
private def hold : Cslib.FLTS Bool Bool := ⟨fun x _ => x⟩

private theorem invariantFalse : IsStepInvariant conditional ({false} : Set Bool) {false} := by
  intro x u hx hu
  obtain rfl := Set.mem_singleton_iff.mp hx
  obtain rfl := Set.mem_singleton_iff.mp hu
  exact rfl

-- The two systems agree on all streams of permitted inputs starting at false.
example (input : ℕ → Bool) (hinput : ∀ n, input n = false) :
    trajectory conditional false input = trajectory hold false input :=
  invariantFalse.trajectory_eq
    (T := hold) (fun ⦃_ _⦄ hx hu => by
      obtain rfl := Set.mem_singleton_iff.mp hx
      obtain rfl := Set.mem_singleton_iff.mp hu
      rfl) rfl hinput

-- Agreement does not extend to the other initial state, even with the permitted input.
example : trajectory conditional true (fun _ => false) 1 ≠
    trajectory hold true (fun _ => false) 1 := by
  simp only [trajectory_succ, trajectory_zero]
  intro h
  exact Bool.noConfusion h

-- Nor does agreement extend to the other input, even from the invariant region.
example : trajectory conditional false (fun _ => true) 1 ≠
    trajectory hold false (fun _ => true) 1 := by
  simp only [trajectory_succ, trajectory_zero]
  intro h
  exact Bool.noConfusion h
