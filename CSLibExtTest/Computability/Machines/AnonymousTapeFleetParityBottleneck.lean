/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.AnonymousTapeFleetParityBottleneck
public meta import CSLibExt.Computability.Machines.AnonymousTapeFleetParityBottleneck

open FleetClock
example : Travels 2 (0:Int) 0 := by simpa using (Travels.left (Travels.right (Travels.start 0)))
example : Travels 1 (2:Int) 1 := Travels.left (Travels.start 2)
