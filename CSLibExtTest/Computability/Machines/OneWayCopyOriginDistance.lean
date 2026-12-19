/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.OneWayCopyOriginDistance
public meta import CSLibExt.Computability.Machines.OneWayCopyOriginDistance

open OriginSweep
#guard ([1,2,0,1] : List Nat).foldl write id 3 == 1
#guard radius 4 (fun i => if i=3 then 1 else 0) 1 == 2
private def goalMap (i : Nat) := if i=3 then 1 else 0
#guard ((Finset.range 4).sum (radius 4 goalMap)) == 4
#guard (List.range 4).map (([1,2,0,1] : List Nat).foldl write id) == [0,0,0,1]
