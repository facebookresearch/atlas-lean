/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.ProductFinalFactorInventory
public meta import CSLibExt.Computability.Automata.ProductFinalFactorInventory

open FactorFinal
private def toggleMachine : DFA Unit Bool := ⟨fun q _ => !q,false,∅⟩
example : Fits toggleMachine toggleMachine (fun z => z.1=true) {true} {true} := by
  intro w; simp

private def firstBit : DFA (Bool × Bool) Bool := ⟨fun _ a => a.1,false,∅⟩
private def secondBit : DFA (Bool × Bool) Bool := ⟨fun _ a => a.2,false,∅⟩
example : ¬∃ L R,Fits firstBit secondBit (fun z => z.1=z.2) L R := by
  rintro ⟨L,R,fit⟩
  have a : false ∈ L ∧ false ∈ R := (fit [(false,false)]).1 rfl
  have b : true ∈ L ∧ true ∈ R := (fit [(true,true)]).1 rfl
  exact Bool.noConfusion ((fit [(true,false)]).2 ⟨b.1,a.2⟩)
