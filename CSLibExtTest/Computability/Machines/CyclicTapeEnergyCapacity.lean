/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.CyclicTapeEnergyCapacity
public meta import CSLibExt.Computability.Machines.CyclicTapeEnergyCapacity

open LapCharge
private def ledger (i : Nat) : Int := if i%3=1 then 4 else 0
#guard level 3 ledger 2 == -1
#guard level 4 ledger 2 == 0
#guard level 4 ledger 5 == 0
