/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.DoublingOrbitCheckpointClock
public meta import CSLibExt.Computability.Machines.DoublingOrbitCheckpointClock

open CheckpointClock
private def x (n : Nat) := if n<3 then n else 3+(n-3)%3
example : hit x 2 3 := by simp [hit,x]
example : ¬hit x 1 2 := by simp [hit,x]
