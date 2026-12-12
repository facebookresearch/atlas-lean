/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.BinaryAdviceStopFrontier
public meta import CSLibExt.Computability.Machines.BinaryAdviceStopFrontier

open StopFrontier
private def stop (q : Nat) : Option Bool := if q=0 then none else if q=1 then some true else some false
private def next (_ : Nat) (b : Bool) := if b then 1 else 0
#guard (frontier stop next 3 0).length == 4
#guard ((tapes 3).map (replay stop next 0)).count (some true) == 7
#guard replay stop next 0 [] == none
