/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ControlTheory.TrajectorySimulation

open ControlTheory

private def withFlag : Cslib.FLTS (ℕ × Bool) (ℕ × Bool) :=
  ⟨fun x u => (x.1 + u.1, u.2)⟩

private def accumulator : Cslib.FLTS ℕ ℕ := ⟨Nat.add⟩

private def forgetFlag : TrajectoryMap withFlag accumulator where
  state := Prod.fst
  input := Prod.fst
  map_tr _ _ := rfl

private def offsetCounter : TrajectoryMap accumulator accumulator where
  state x := 7 + x
  input := id
  map_tr x u := (Nat.add_assoc 7 x u).symm

-- Flag changes in the inputs and the initial state are invisible to the observation.
example (left right : ℕ → Bool) (flag : Bool) :
    observations withFlag Prod.fst (3, flag) (fun n => (n + 1, left n)) =
      observations withFlag Prod.fst (3, !flag) (fun n => (n + 1, right n)) :=
  (forgetFlag.observations_eq id (3, flag) (fun n => (n + 1, left n))).trans
    (forgetFlag.observations_eq id (3, !flag) (fun n => (n + 1, right n))).symm

-- Forget the flags and then shift the counter by seven before comparing the trajectories.
example : 7 + (trajectory withFlag (3, false) (fun n => (n + 1, true)) 2).1 = 13 := by
  have h := congrFun ((offsetCounter.comp forgetFlag).map_trajectory
    (3, false) (fun n => (n + 1, true))) 2
  have htarget : trajectory accumulator 10 (fun n => n + 1) 2 = 13 := by
    rw [trajectory_succ, trajectory_succ, trajectory_zero]
    rfl
  exact h.trans htarget
