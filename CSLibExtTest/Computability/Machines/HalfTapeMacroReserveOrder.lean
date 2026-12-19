/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.HalfTapeMacroReserveOrder
public meta import CSLibExt.Computability.Machines.HalfTapeMacroReserveOrder

open MacroReserve
private def s : List Job := [(4,0),(3,5),(1,3)]
#guard reserve s 0 == 7
#guard reserve (s.mergeSort before) 0 == 1
#guard replay (s.mergeSort before) 1 == some 1
#guard replay s 6 == none
#guard reserve (s.mergeSort before) 8 == 8
