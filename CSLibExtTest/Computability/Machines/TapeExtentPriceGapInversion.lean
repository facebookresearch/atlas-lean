/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.TapeExtentPriceGapInversion
public meta import CSLibExt.Computability.Machines.TapeExtentPriceGapInversion

open ExtentBill
#guard spans 1 [2,5,0] [false,true,false] == some [4,2]
#guard bill 2 [2,5,0] [false,true,false] == some 10
#guard price 2 [2,5,0] == 10
#guard price 3 [2,5,0] == 12
#guard bill 2 [2,5,0] [true,true,false] == some 10
#guard bill 2 [2,5,0] [false,false,false] == some 13
#guard price 2 [0,5,2] == price 2 [2,5,0]
#guard spans 1 [0] [] == none
