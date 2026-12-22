/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.RightEndedAddition
public meta import CSLibExt.Computability.Machines.RightEndedAddition

open RightEndedAdder
#guard run 12 (.add false [true,true,true] [] [true] []) ==
  .stop [true,true,true] [false,false,false,true]
#guard run 10 (.add false [true,false] [] [false,true] []) == .stop [false,true] [true,true]
#guard run 5 (.add false [] [] [] []) == .stop [] []
#guard tick (.back [true] [true,false] [false]) == .back [true] [false] [true,false]
#guard run 8 (.add false [false,true] [] [] []) == .stop [true,false] [false,true]
