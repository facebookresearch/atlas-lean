/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.ScratchCycleExchangeMinimum
public meta import CSLibExt.Computability.Machines.ScratchCycleExchangeMinimum

open ScratchCycle
#guard (run [0,1,0] none (some : Nat → Option Nat)).2 0 == some 1
