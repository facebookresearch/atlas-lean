/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.ParallelTapeInversionClearance
public meta import CSLibExt.Computability.Machines.ParallelTapeInversionClearance

open ParallelTape
#guard clock [1,1,1,1] == 4
#guard clock [4,1] == 4
#guard clock [0,0] == 0
