/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ControlTheory.CascadeSystem

open ControlTheory

private def sum : Cslib.FLTS ℕ ℕ := ⟨fun x u => x + u⟩
private def digits : Cslib.FLTS ℕ ℕ := ⟨fun x u => 10 * x + u⟩

-- The upstream states start 2, 3, 5. The downstream consumes 2 then 3, not 3 then 5.
example : observations (cascadeSystem sum digits id) (id ∘ Prod.snd)
    (2, 0) (fun n => n + 1) 2 = 23 := by
  refine (congrFun (observations_cascadeSystem_snd sum digits id id (2, 0) (fun n => n + 1)) 2).trans ?_
  simp only [observations_apply, trajectory_succ, trajectory_zero]
  rfl

-- In three stages the last state reads the initial middle state, then its first updated state.
example : trajectory (cascadeSystem sum (cascadeSystem digits sum id) id)
    (2, 0, 1) (fun n => n + 1) 2 = (5, 23, 3) := by
  have h := congrFun (trajectory_cascadeSystem_assoc sum digits sum id id ((2, 0), 1)
    (fun n => n + 1)) 2
  refine h.symm.trans ?_
  simp only [trajectory_succ, trajectory_zero, cascadeSystem_tr]
  rfl
