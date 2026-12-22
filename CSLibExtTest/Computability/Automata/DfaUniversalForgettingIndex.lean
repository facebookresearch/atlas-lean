/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.DfaUniversalForgettingIndex
public meta import CSLibExt.Computability.Automata.DfaUniversalForgettingIndex

open ForgetIndex
private def resetD : DFA Bool Bool := ⟨fun _ a => a,false,∅⟩
example (p q : Bool) : (layer resetD 1).r p q := by
  intro w len; cases w with | nil => contradiction | cons b w => rfl

private def countdown : DFA Unit (Fin 3) :=
  ⟨fun q _ => ⟨q.val-1,by omega⟩,0,∅⟩

example : ¬(layer countdown 1).r 2 1 := by
  intro h; have bad := h [()] rfl; contradiction

example (p q : Fin 3) : (layer countdown 2).r p q := by
  intro w len
  cases w with
  | nil => contradiction
  | cons a w => cases w with
    | nil => simp at len
    | cons b w => cases w with
      | nil => apply Fin.ext; change (p.val-1)-1=(q.val-1)-1; omega
      | cons c w => simp at len
