/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ControlTheory.ParallelTrajectories

open ControlTheory

private def decimal : Cslib.FLTS ℕ ℕ := ⟨fun x u => 10 * x + u⟩
private def latch : Cslib.FLTS Bool Bool := ⟨fun _ u => u⟩

-- The decimal display uses the first input; the latch follows the other input independently.
example : observations (parallelSystem decimal latch) (fun p => (p.1 + 1, !p.2))
    (0, false) (fun n => (n + 1, n == 0)) 2 = (13, true) := by
  have h := congrFun (observations_parallelSystem decimal latch (fun x => x + 1) Bool.not
    (0, false) (fun n => (n + 1, n == 0))) 2
  refine h.trans ?_
  rw [observations_apply, observations_apply]
  -- Unfold only the two concrete recurrences, not the opaque trajectory implementation.
  simp only [trajectory_succ, trajectory_zero, Function.comp_apply]
  rfl

-- Both endpoints can be achieved in one step without requiring identical input schedules.
example : ∃ input : ℕ → ℕ × Bool,
    trajectory (parallelSystem decimal latch) (0, false) input 1 = (7, true) := by
  apply (exists_trajectory_parallelSystem_eq_iff decimal latch (0, false) (7, true) 1).mpr
  refine ⟨⟨fun _ => 7, ?_⟩, ⟨fun _ => true, ?_⟩⟩
  · rw [trajectory_succ, trajectory_zero]
    rfl
  · rw [trajectory_succ, trajectory_zero]
    rfl

private def noInput : Cslib.FLTS Unit Empty := ⟨fun _ u => u.elim⟩

-- The endpoint equivalence quantifies over total streams, even at time zero.
example : ¬ ∃ input : ℕ → ℕ × Empty,
    trajectory (parallelSystem decimal noInput) (0, ()) input 0 = (0, ()) := by
  intro h
  obtain ⟨input, _⟩ :=
    ((exists_trajectory_parallelSystem_eq_iff decimal noInput (0, ()) (0, ()) 0).mp h).2
  exact (input 0).elim
