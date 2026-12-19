/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.GateScanSwitchMultiplicities
public meta import MathlibExt.Complexity.GateScanSwitchMultiplicities

open GateScan
#guard ((patterns 4 2 2).filter (fun s => changes none s=3)).length == 2
#guard changes none [false,false,true] == 1
#guard patterns 0 0 0 == [[]]
#guard merge [true,false,true] [7] [3,5] == some [Sum.inr 3,Sum.inl 7,Sum.inr 5]
#guard merge [true,false,true] [7,9] [3,5] == none
#guard ((patterns 3 2 1).filter (fun s => changes none s=1)).length*2 == 4
