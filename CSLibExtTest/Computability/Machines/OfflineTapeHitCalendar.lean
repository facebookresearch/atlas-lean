/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.OfflineTapeHitCalendar
public meta import CSLibExt.Computability.Machines.OfflineTapeHitCalendar

open HitCalendar
private def req (i : Nat) := [0,1,0,1,0].getD i 0
#guard live req {2,3} 2 == {0,1}
#guard live req {2,3} 4 == ∅
#guard live req {0} 0 == {0}
example : ¬∃ C,Schedule 5 req (fun _ => 1) C ∧
    ∀ i < 5,req i ∈ C i ↔ i ∈ ({2,3} : Finset Nat) := by
  intro h; have lim := ((calendar 5 req {2,3} (by decide) (fun _ => 1)).1.1 h).2 2 (by decide)
  exact (by decide : ¬(live req {2,3} 2).card≤1) lim
