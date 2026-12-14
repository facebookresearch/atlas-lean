/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ControlTheory.DiscreteTimeSystem

/-!
# Encoding time-dependent updates with a clock state

Adjoin a natural-number clock to the state of a deterministic system. The autonomous update
selects the transition at the current clock value and advances the clock by one. Its trajectory
projects to the recurrence for the time-dependent update, even when starting at a nonzero time.
-/

@[expose] public section

namespace ControlTheory

variable {X U : Type*}

/-- Add a clock to a time-dependent state update and regard the result as autonomous. -/
def clocked (step : ℕ → X → X) : Cslib.FLTS (ℕ × X) Unit :=
  autonomous fun p => (p.1 + 1, step p.1 p.2)

/-- Each transition uses the stored clock before advancing it. -/
theorem clocked_tr (step : ℕ → X → X) (p : ℕ × X) (u : Unit) :
    (clocked step).tr p u = (p.1 + 1, step p.1 p.2) :=
  autonomous_tr _ p u

/-- After `n` transitions, the clock has advanced by `n` from its supplied starting value. -/
theorem trajectory_clocked_time (step : ℕ → X → X) (start : ℕ) (x : X) (n : ℕ) :
    (trajectory (clocked step) (start, x) (fun _ => ()) n).1 = start + n := by
  induction n with
  | zero => rw [trajectory_zero, Nat.add_zero]
  | succ n ih => simp only [trajectory_succ, clocked_tr, ih, Nat.add_succ]

/-- The projected states follow the original time-dependent update at time `start + n`. -/
theorem trajectory_clocked_state_succ (step : ℕ → X → X) (start : ℕ) (x : X) (n : ℕ) :
    (trajectory (clocked step) (start, x) (fun _ => ()) (n + 1)).2 =
      step (start + n) (trajectory (clocked step) (start, x) (fun _ => ()) n).2 := by
  rw [trajectory_succ, clocked_tr, trajectory_clocked_time]

/-- Pairing a state stream with the clock gives the augmented trajectory if the stream has
the supplied initial state and satisfies the time-dependent recurrence. -/
theorem trajectory_clocked_eq_of_recurrence (step : ℕ → X → X) (start : ℕ) (x : X)
    (states : ℕ → X) (h₀ : states 0 = x)
    (hstep : ∀ n, states (n + 1) = step (start + n) (states n)) :
    trajectory (clocked step) (start, x) (fun _ => ()) = fun n => (start + n, states n) := by
  symm
  apply eq_trajectory_of_recurrence (clocked step) (start, x) (fun _ => ())
  · simp only [Nat.add_zero, h₀]
  · intro n
    rw [clocked_tr]
    exact Prod.ext rfl (hstep n)

/-- For a fixed input schedule, the second coordinate is the input-driven trajectory under
that schedule shifted to the clock's starting time. -/
theorem trajectory_clocked_of_input (S : Cslib.FLTS X U) (input : ℕ → U) (start : ℕ) (x : X) :
    trajectory (clocked (fun t y => S.tr y (input t))) (start, x) (fun _ => ()) =
      fun n => (start + n, trajectory S x (fun i => input (start + i)) n) :=
  trajectory_clocked_eq_of_recurrence _ start x _ (trajectory_zero S x _)
    (trajectory_succ S x _)

end ControlTheory
