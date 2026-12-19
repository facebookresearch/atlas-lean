/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.ParallelZeroTrafficClock
public meta import CSLibExt.Computability.Machines.ParallelZeroTrafficClock

open TrafficClock
#guard clock 0 [1,1,1] == 3
#guard eager 0 [1,1,1] == [0,1,1]
#guard clock 0 [0,2,4] == 4
example : (eager 0)^[3] [1,1,1]=[0,0,0] := rfl
example : Tick 0 [1,1] [0,1] := .move (by decide) (.stay (.nil _))
example : ¬Tick 0 [1,1] [0,0] := by intro h; cases h with | move _ f => cases f; omega
