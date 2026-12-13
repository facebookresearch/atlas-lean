/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ControlTheory.DiscreteTimeSystem

/-!
# Restarting input-driven trajectories

The recurrence of an input-driven trajectory lets one restart it at an intermediate
state and discard inputs strictly before the restart. At a finite time, only the
preceding input prefix can affect the state.

The transition convention follows S. M. LaValle, *Planning Algorithms*, §2.1.1,
[Equation (2.1)](https://msl.cs.uiuc.edu/~lavalle/planning/node37.html#eqn:firstste).
The statements below are derived from the recurrence.
-/

public section

namespace ControlTheory

variable {X U : Type*}

/-- The suffix of a deterministic trajectory starting at time `start` is the
trajectory from the state at that time, with the input stream shifted by `start`.
The first transition after restarting consumes `input start`. -/
theorem trajectory_restart (S : Cslib.FLTS X U) (x₀ : X) (input : ℕ → U) (start : ℕ) :
    (fun n => trajectory S x₀ input (start + n)) =
      trajectory S (trajectory S x₀ input start) (fun n => input (start + n)) := by
  refine eq_trajectory_of_recurrence S (trajectory S x₀ input start)
    (fun n => input (start + n)) ?_ ?_
  · simp only [Nat.add_zero]
  · intro n
    change trajectory S x₀ input (start + (n + 1)) =
      S.tr (trajectory S x₀ input (start + n)) (input (start + n))
    rw [Nat.add_succ, trajectory_succ]

/-- From the same initial state, input streams that agree at every index strictly
before `n` give the same state at time `n`. Agreement at `n` is not needed. -/
theorem trajectory_eq_of_input_eq_before (S : Cslib.FLTS X U) (x₀ : X)
    {input input' : ℕ → U} (n : ℕ) (h : ∀ k < n, input k = input' k) :
    trajectory S x₀ input n = trajectory S x₀ input' n := by
  revert h
  induction n with
  | zero =>
    intro _
    simp only [trajectory_zero]
  | succ n ih =>
    intro h
    have hprefix := ih fun k hk => h k (Nat.lt_trans hk (Nat.lt_succ_self n))
    rw [trajectory_succ S x₀ input n, trajectory_succ S x₀ input' n, hprefix,
      h n (Nat.lt_succ_self n)]

end ControlTheory
