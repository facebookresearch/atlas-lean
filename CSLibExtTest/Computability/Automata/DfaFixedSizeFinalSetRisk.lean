/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.DfaFixedSizeFinalSetRisk
public meta import CSLibExt.Computability.Automata.DfaFixedSizeFinalSetRisk

import Mathlib.Data.Fintype.Powerset

open FinalBudget
private def m : DFA Bool Bool := ⟨fun _ a => a,false,∅⟩
private def w (j : Fin 3) := [decide (j.val=0)]
private def y (j : Fin 3) := decide (j.val≠2)
#guard risk m w y (fun _ => 1) {true} == 1
#guard gain m w y (fun _ => 1) false == 0
private def emptyWord (_ : Unit) : List Bool := []
example : (Finset.univ : Finset (Finset Bool)).filter (fun s => s.card=1 ∧
    risk m emptyWord (fun _ => false) (fun _ => 0) s=0) = {{false},{true}} := by decide
example : risk m w y (fun _ => 1) ∅=2 ∧ risk m w y (fun _ => 1) Finset.univ=1 := by decide
