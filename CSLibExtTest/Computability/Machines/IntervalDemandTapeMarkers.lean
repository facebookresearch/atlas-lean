/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.IntervalDemandTapeMarkers
public meta import CSLibExt.Computability.Machines.IntervalDemandTapeMarkers

open TapeMarks
#guard load {1,2,5} 1 4 == 2
#guard load {1,2,5} 3 1 == 0
#guard load {1,2,5} 4 5 == 1
private def sites : Finset Nat := {0,1,2}
private def left (b : Bool) : Nat := if b then 1 else 0
private def right (b : Bool) : Nat := if b then 2 else 1
example : ∃ T : Finset Nat,T ⊆ sites ∧ (∀ b,1≤load T (left b) (right b)) ∧ T.card≤1 := by
  obtain ⟨T,_,ok,opt⟩ := (greedy sites ∅ (by simp) left right (fun _ => 1)).2.2 (by decide)
  refine ⟨T,ok.2.1,ok.2.2,?_⟩
  have bound := opt {1} ⟨by simp,by decide,by decide⟩; simpa using bound
