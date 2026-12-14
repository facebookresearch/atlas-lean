/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ControlTheory.FirstHitTime

open ControlTheory

private def addInput : Cslib.FLTS Nat Nat := ⟨(· + ·)⟩
private def atLeastFour (x : Nat) : Bool := decide (4 ≤ x)
private def input (n : Nat) : Nat := if n = 0 then 3 else if n = 1 then 1 else 0
private def changed (n : Nat) : Nat := if n = 0 then 3 else if n = 1 then 1 else 10

-- Test the inclusive boundary, a failure before it, and success without consuming an input.
example : firstHitWithin addInput atLeastFour 1 0 input = none ∧
    firstHitWithin addInput atLeastFour 2 0 input = some 2 ∧
    firstHitWithin addInput atLeastFour 0 4 input = some 0 := ⟨rfl, rfl, rfl⟩

example : atLeastFour (trajectory addInput 0 input 2) = true ∧
    ∀ j < 2, atLeastFour (trajectory addInput 0 input j) = false :=
  ((firstHitWithin_eq_some_iff addInput atLeastFour 2 0 input 2).mp rfl).2

-- The input at index two and all later inputs may change without affecting this search.
example : firstHitWithin addInput atLeastFour 2 0 input =
    firstHitWithin addInput atLeastFour 2 0 changed := by
  apply firstHitWithin_eq_of_agreeBefore
  intro j hj
  have cases : j = 0 ∨ j = 1 := by omega
  rcases cases with rfl | rfl <;> rfl
