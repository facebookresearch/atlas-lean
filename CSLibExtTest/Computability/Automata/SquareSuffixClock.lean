/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.SquareSuffixClock
public meta import CSLibExt.Computability.Automata.SquareSuffixClock

import Mathlib.Tactic
open SquareSuffix
private def oddDFA : DFA Unit Bool := ⟨fun s _ => !s,false,{true}⟩
example : Language.IsRegular {x | ∃ y : List Unit, y.length = x.length^2 ∧ x++y ∈ oddDFA.accepts} :=
  language ⟨Bool,inferInstance,oddDFA,rfl⟩
example (x y : List Unit) (h : y.length = x.length^2) : (x++y).length % 2 = 0 := by
  rw [List.length_append,h]; rcases Nat.even_or_odd x.length with ⟨i,e⟩ | ⟨i,e⟩ <;> rw [e] <;>
    ring_nf <;> omega
