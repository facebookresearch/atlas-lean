/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.CheckpointHeadDirectionCompletions
public meta import CSLibExt.Computability.Machines.CheckpointHeadDirectionCompletions

open HeadBridge
private def w (_ : Fin 4) : Option Bool := none
#guard (holes w).card == 4
example : Nat.card ((i : Fin 1) → Fills w 0 0)=6 := by
  have h := (checkpoints 1 (fun _ => 4) (fun _ => w) (fun _ => 0)).2
  exact h.trans (by decide)
example : ¬Nonempty (Fills w 0 1) := by
  intro h
  have con := ((checkpoints 1 (fun _ => 4) (fun _ => w) (fun i => (i.val:Int))).1 0).mp h
  exact (by decide : ¬(0≤(5:Int) ∧ 5≤2*(4:Int) ∧ (5:Int)%2=0)) con
