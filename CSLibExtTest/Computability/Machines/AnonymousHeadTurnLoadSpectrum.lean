/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.AnonymousHeadTurnLoadSpectrum
public meta import CSLibExt.Computability.Machines.AnonymousHeadTurnLoadSpectrum

open FleetTurn Finset
private def outer (i : Nat) := if i=0 ∨ i=2 then 1 else 0
private def mid (i : Nat) := if i=1 then 2 else 0
private def depart (i : Nat) := if i=0 then 1 else 0
private def split (i : Nat) := if i=1 then 1 else 0
private theorem first : transport outer mid depart := by
  refine ⟨?_,rfl,rfl,?_⟩ <;> intro i <;> rcases i with _|_ | _ | ⟨i⟩ <;> simp [outer,mid,depart]
private theorem second : transport mid outer split := by
  refine ⟨?_,rfl,rfl,?_⟩ <;> intro i <;> rcases i with _|_ | _ | ⟨i⟩ <;> simp [outer,mid,split]
-- Two heads meet at one and split again. A single reversal cannot explain the frames.
example :
    let A := fun i : Nat => if i=0 then 0 else depart (i-1)
    ¬∃ z : Nat → Nat,(∀ i<2,∃ a b c d : Nat,a+b=A i ∧ a+c=split i ∧
      a+b+c+d=mid i ∧ z i=b+c) ∧ (∑ i ∈ range 2,z i)=1 := by
  intro A e
  have h := ((spectrum 2 outer mid outer depart split first second).2 1).1 e
  exact (by decide : ¬1%2=0) h.2.2
