/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.ErasedWriteScenarioOrderGeodesics
public meta import CSLibExt.Computability.Machines.ErasedWriteScenarioOrderGeodesics

open WriteFiber
private def atom (i : Nat) : Option Nat := if i=1 then some 7 else some 2
#guard readout atom [2,1,0] == readout atom [0,1,2] && inversions [2,1,0] == 3
-- The full inversion distance is achievable without changing any common colored snapshot.
example : Path (fun w => ∀ o : Nat → Option Nat,readout o [2,1,0]=readout o [0,1,2] →
    readout o w=readout o [0,1,2]) [2,1,0] [0,1,2] 3 :=
  (geodesic [2,1,0] [0,1,2] (by decide) (by decide)).1
