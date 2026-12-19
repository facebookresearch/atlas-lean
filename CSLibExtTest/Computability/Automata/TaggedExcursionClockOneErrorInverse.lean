/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.TaggedExcursionClockOneErrorInverse
public meta import CSLibExt.Computability.Automata.TaggedExcursionClockOneErrorInverse

import Mathlib.Tactic
open TourDeck Finset
private def a (i : Fin 2) := if i=0 then 1 else 3
private def b (_ : Fin 2) := 2
private theorem four (v : Fin 2 → Nat) (t : Nat) :
    freq v t=(if 0=t then 1/3 else 0)+(if v 0=t then 1/6 else 0)+
      (if v 1=t then 1/6 else 0)+(if v 0+v 1=t then 1/3 else 0) := by
  classical
  have e : (univ : Finset (Fin 2)).powerset={∅,{0},{1},{0,1}} := by decide
  have a : (∅:Finset (Fin 2)) ∉ ({ {0},{1},{0,1}} : Finset (Finset (Fin 2))) := by decide
  have b : ({0}:Finset (Fin 2)) ∉ ({ {1},{0,1}} : Finset (Finset (Fin 2))) := by decide
  have c : ({1}:Finset (Fin 2)) ∉ ({ {0,1}} : Finset (Finset (Fin 2))) := by decide
  rw [freq,e,sum_insert a,sum_insert b,sum_insert c,sum_singleton]
  norm_num [sum_pair,wt,Nat.choose,add_assoc]
example : ∀ k : Fin 5, (freq a k ≠ freq b k) ↔ k.val ∈ [1,2,3] := by
  intro k; fin_cases k <;> norm_num [four,a,b]
