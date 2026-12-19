/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.TapeBlockReuseDistanceCurve
public meta import CSLibExt.Computability.Machines.TapeBlockReuseDistanceCurve

open TapeCache
#guard log [] [0,1,1,0] == [none,none,some 0,some 1]
#guard hits 1 [] [0,1,1,0] == [false,false,true,false]
#guard hits 2 [] [0,1,1,0] == [false,false,true,true]
#guard hits 0 [] [1,1,2,1] == [false,false,false,false]
#guard (hits 2 [] [0,1,2,2,0]).count false == (hits 3 [] [0,1,2,2,0]).count false+1
