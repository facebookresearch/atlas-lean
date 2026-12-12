/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.ParseTurnInventoryFlowInversion
public meta import CSLibExt.Computability.Languages.ParseTurnInventoryFlowInversion

open TurnFlow Multiset
#guard turns [true,false,true] == (1,2)
example : Grow {[]} {(0,0)} {[false],[true]} := Grow.fork [] 0 (.stop _)
