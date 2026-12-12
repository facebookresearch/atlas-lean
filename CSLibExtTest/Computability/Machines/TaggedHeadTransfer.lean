/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.TaggedHeadTransfer
public meta import CSLibExt.Computability.Machines.TaggedHeadTransfer

open TaggedHead
private def tab : List ((Nat × Bool) × (Nat × Bool × Bool)) :=
  [((1,false),(2,true,true)),((2,false),(3,true,false))]
#guard update false tab (records [] 1 false []) == some (records [true] 2 false [])
#guard update false tab (records [true] 2 false []) == some (records [] 3 true [true])
#guard update false tab (records [] 2 false []) == none
#guard update false tab [(none,false)] == none
#guard update false tab (records [] 4 true []) == none
