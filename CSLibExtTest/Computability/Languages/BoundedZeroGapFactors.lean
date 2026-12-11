/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.BoundedZeroGapFactors
public meta import CSLibExt.Computability.Languages.BoundedZeroGapFactors

open ZeroGaps
#guard scan 0 [] == ([],0)
#guard scan 0 [true,true,false,true] == ([0,0,1],0)
#guard scan 0 [false,false,false,true,false] == ([3],1)
#guard render [2,0] 4 == [false,false,true,true,false,false,false,false]
example (w : List Bool) := (coordinates w 4 (by decide)).2
