/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.AttainableTollDeficitClasses
public meta import CSLibExt.Computability.Automata.AttainableTollDeficitClasses

open TollClasses
private def coins (b : Bool) := if b then 6 else 4
private theorem posCoin : ∃ a, 0<coins a := ⟨false,by decide⟩
example : pay coins [false,false]=8 ∧ pay coins [false,true]=10 := by decide
example : ceiling coins posCoin (11-8)=ceiling coins posCoin (11-10) := by
  apply (classes ..).1.mpr; intro w; cases w with
  | nil => decide
  | cons a w => cases a <;> simp [pay,coins] <;> omega
