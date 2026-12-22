/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.TapeRingClockReversingIntervals
public meta import CSLibExt.Computability.Machines.TapeRingClockReversingIntervals

open ReverseClock
#guard flip 1 4 0 == 0 && flip 1 4 1 == 4 && flip 1 4 4 == 1
