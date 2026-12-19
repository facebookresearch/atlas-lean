/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.PalindromicDfaWitnessDepth
public meta import CSLibExt.Computability.Automata.PalindromicDfaWitnessDepth

open PalDepth
private def m : DFA Unit (Fin 3) := ⟨fun i _ => i+1,0,{2}⟩
example : ¬layer m 0 0 2 := by simp [layer,m]
example : layer m 1 0 2 := Or.inr ⟨(),1,Or.inl rfl,by decide⟩
example : ([(),()] : List Unit).Palindrome := .cons_concat () .nil
private def noLetters : DFA Empty Bool := ⟨fun _ a => Empty.elim a,false,∅⟩
example : layer noLetters 3 false false := Or.inl (Or.inl (Or.inl (Or.inl rfl)))
