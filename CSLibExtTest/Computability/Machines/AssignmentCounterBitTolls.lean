/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.AssignmentCounterBitTolls
public meta import CSLibExt.Computability.Machines.AssignmentCounterBitTolls

open CounterTolls
#guard cycle 8 [false,false,false] == ([false,false,false],14,1)
#guard cycle 3 [true,true] == ([false,true],5,1)
#guard cycle 5 [] == ([],0,5)
