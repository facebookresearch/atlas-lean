/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.ClosedTapePatrolQuotaWindow
public meta import CSLibExt.Computability.Machines.ClosedTapePatrolQuotaWindow

open TapePatrol
#guard seen 3 [false,true,true,false] == Finset.Icc (2 : Int) 4
#guard pos 3 [false,true,true,false] 4 == 3
#guard seen (-2) [] == {-2}
example : ¬∃ s : List Bool,s.length≤5 ∧ pos 0 s s.length=0 ∧ ({-1,2} : Finset Int) ⊆ seen 0 s := by
  intro h
  obtain ⟨l,r,_,_,cost,inc⟩ := ((patrol 0 (fun S => ({-1,2} : Finset Int) ⊆ S)
    (fun _ _ sub pre => pre.trans sub) 5).1).1 h
  have a := Finset.mem_Icc.mp (inc (show (-1:Int) ∈ ({-1,2}:Finset Int) by decide))
  have b := Finset.mem_Icc.mp (inc (show (2:Int) ∈ ({-1,2}:Finset Int) by decide)); omega
