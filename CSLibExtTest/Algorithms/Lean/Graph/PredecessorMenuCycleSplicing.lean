/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Graph.PredecessorMenuCycleSplicing
public meta import CSLibExt.Algorithms.Lean.Graph.PredecessorMenuCycleSplicing

open CycleSplice
#guard circle [1,0,0] == [0,2,1,3]
#guard decode 3 [0,2,1,3] == some [1,0,0]
#guard ((histories (fun j => Finset.range j) 4).image circle).card == 24
private def menu (j : Nat) : Finset Nat := if j≤2 then {0} else {1,2}
#guard ((histories menu 3).image circle).card == 2
#guard [0,2,1,3] ∈ (histories menu 3).image circle
#guard [0,1,2,3] ∉ (histories menu 3).image circle
