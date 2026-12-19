/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.TwoSweepTapeGapBridgePricing
public meta import CSLibExt.Computability.Machines.TwoSweepTapeGapBridgePricing

open GapInk
#guard bill 8 3 [(1,true,true),(2,true,true)] == 6
#guard bill 8 3 [(1,true,true),(2,false,false)] == 12
