/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ControlTheory.TrajectoryHistory

open ControlTheory

private def increment : Cslib.FLTS ℕ Unit := ⟨fun x _ => x + 1⟩
private def initial (i : Fin 3) : ℕ := 4 + i.val

-- At time one, the oldest slot reads initial slot one, not initial slot zero.
example : trajectory (historySystem increment 2) initial (fun _ => ()) 1 2 = 5 := by
  rw [trajectory_history_initial increment initial (fun _ => ()) 1 2 (by decide)]
  rfl

-- At time two the oldest slot has just acquired the original initial state.
example : trajectory (historySystem increment 2) initial (fun _ => ()) 2 2 = 4 := by
  rw [trajectory_history_of_age_le increment initial (fun _ => ()) 2 2 (by decide)]
  exact trajectory_zero increment 4 (fun _ => ())

-- The same slot gives an exact two-step observation delay, at every subsequent offset.
example (n : ℕ) :
    observations (historySystem increment 2) (fun h => h 2) initial (fun _ => ()) (n + 2) =
      observations increment id 4 (fun _ => ()) n :=
  observations_history_delay increment id initial (fun _ => ()) (2 : Fin 3) n

-- Depth zero adds no observable delay.
example (x n : ℕ) :
    trajectory (historySystem increment 0) (fun _ => x) (fun _ => ()) n 0 =
      trajectory increment x (fun _ => ()) n :=
  trajectory_history_zero increment (fun _ : Fin 1 => x) (fun _ => ()) n
