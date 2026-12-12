/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.PredecessorReturn
public meta import CSLibExt.Computability.Machines.PredecessorReturn

open PredecessorReturn
private def execute (w : List Bool) (n : Nat) := (List.range n).foldl (fun s _ => tick s) (.borrow w [])
#guard execute [true] 3 == .stopped [false]
#guard execute [false,false,false,true] 9 == .stopped [true,true,true]
#guard execute [false,true,true] 5 == .stopped [true,false,true]
#guard execute [false,false] 3 == .underflow
