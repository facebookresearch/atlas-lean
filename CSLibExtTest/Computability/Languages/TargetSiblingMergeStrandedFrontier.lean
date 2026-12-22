/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.TargetSiblingMergeStrandedFrontier
public meta import CSLibExt.Computability.Languages.TargetSiblingMergeStrandedFrontier

open SiblingMerge Finset
example : ready {0,1} 4 (fun _ : Nat => 1) {0,1,2,3} := by unfold ready; decide
example : ¬ready {0,1} 4 (fun i : Nat => if i=1 then 3 else 1) {0,1,2,3} := by
  unfold ready; decide

-- Two equal pairs can merge in either order, but their two parents have no eligible target pair.
private def children (b : Bool) : Finset Nat := if b then {2,3} else {0,1}
example : (∀ k,ready (children k) (if k then 5 else 4) (fun _ => 1) {0,1,2,3}) ∧
    (∀ k,¬ready (children k) (if k then 5 else 4) (fun _ => 1) {4,5}) := by
  unfold ready; decide
