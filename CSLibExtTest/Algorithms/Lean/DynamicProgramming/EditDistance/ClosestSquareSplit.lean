/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.EditDistance.ClosestSquareSplit
public meta import CSLibExt.Algorithms.Lean.DynamicProgramming.EditDistance.ClosestSquareSplit

open Cslib.Algorithms.Lean.SquareEdit
#guard splitBill [1,2,1,2] 2 == 0
#guard splitBill [1,2,1] 2 == 1
#guard splitBill ([] : List Nat) 0 == 0
#guard (List.range 4).map (splitBill [1,2,1]) == [3,1,1,3]
example : ∃ k≤([1,2,1] : List Nat).length,∀ v : List Nat,
    splitBill [1,2,1] k≤(Cslib.Algorithms.Lean.editDistance [1,2,1] (v++v)).ret.distance := by
  obtain ⟨k,km,h⟩ := (nearest [1,2,1]).1
  exact ⟨k,km,((nearest [1,2,1]).2 k km h).2⟩
