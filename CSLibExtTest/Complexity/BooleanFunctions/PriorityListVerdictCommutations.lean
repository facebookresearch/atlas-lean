/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.BooleanFunctions.PriorityListVerdictCommutations
public meta import CSLibExt.Complexity.BooleanFunctions.PriorityListVerdictCommutations

open PriorityBits
private def label (i : Nat) := decide (i=2)
#guard scan label true {0,2} [0,1,2] == false
#guard scan label true {0,2} [2,1,0] == true
example : Swap label [0,1,2] [1,0,2] := ⟨[],0,1,[2],rfl,rfl,rfl⟩
example : ∀ s,scan label true s [0,1,2]=scan label true s [1,0,2] := by
  have perm := List.Perm.swap 1 0 [2]
  have h := equivalence label true [0,1,2] [1,0,2] (by decide) perm
  exact h.1.2 (h.2.2 (.single ⟨[],0,1,[2],rfl,rfl,rfl⟩))
