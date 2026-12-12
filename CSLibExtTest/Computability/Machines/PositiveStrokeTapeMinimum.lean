/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.PositiveStrokeTapeMinimum
public meta import CSLibExt.Computability.Machines.PositiveStrokeTapeMinimum

open TapeStroke
#guard height [(0,2),(1,3),(1,2)] 1 == 3
#guard rises (fun i => if i=1 then 3 else 1) 1 == 2
private def target (i : Nat) := [2,1,3,0,2].getD i 0
#guard ((List.range 5).map (rises target)).sum == 6
example : ∃ s : List (Nat × Nat), (∀ i<5,height s i=target i) ∧ s.length=6 := by
  obtain ⟨s,ok,_,ln,_⟩ := (minimum 5 target).2; exact ⟨s,ok.2,ln⟩
