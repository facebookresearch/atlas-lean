/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.BooleanFunctions.PolarityBlindThresholdAuditWinding
public meta import CSLibExt.Complexity.BooleanFunctions.PolarityBlindThresholdAuditWinding

import Mathlib.Tactic
open BlindWind
private def fee (i j : Fin 5) : ℤ := if j=i+2 ∨ i=j+2 then 3 else 0
private def turn (i j : Fin 5) : ℤ := if j ≤ i then 1 else 0
example : bill fee [0,3,1,4,2,0]=15 ∧ bill turn [0,3,1,4,2,0]=2 := by decide
example : ∃ p : Fin 5 → ℤ, p 0=0 ∧ Monotone p ∧
    ∀ i j, fee i j ≤ p j-p i+turn i j*8 := by
  refine ⟨![0,2,3,5,6],rfl,?_,?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> decide
  · decide

private def bearing (i j : Fin 5) : ℤ := (j.val : ℤ)-i.val+5*turn i j
private def hit (i j : Fin 5) : ℤ := if j=i+2 ∨ i=j+2 then 1 else 0
private theorem bound (a b : Fin 5) (s : List (Fin 5)) :
    bill fee (a::s++[b])=3*bill hit (a::s++[b]) ∧
    2*bill fee (a::s++[b]) ≤ 3*bill bearing (a::s++[b]) ∧
    bill bearing (a::s++[b])=(a.val : ℤ)-b.val+5*bill turn (a::s++[b]) := by
  have one (u v : Fin 5) : fee u v=3*hit u v ∧ 2*fee u v≤3*bearing u v := by
    fin_cases u <;> fin_cases v <;> decide
  induction s generalizing a with
  | nil =>
    have o:=one b a
    change fee b a+0=3*(hit b a+0) ∧ 2*(fee b a+0)≤3*(bearing b a+0) ∧
      bearing b a+0=(a.val:ℤ)-b.val+5*(turn b a+0)
    dsimp [bearing] at o ⊢; omega
  | cons v s ih =>
    simp only [List.cons_append,bill]; obtain ⟨p,q,r⟩:=ih v; obtain ⟨f,g⟩:=one v a
    dsimp [bearing] at *; omega
example (a : Fin 5) (s : List (Fin 5)) (single : bill turn (a::s++[a])=1) :
    bill fee (a::s++[a])≤6 := by
  obtain ⟨p,q,r⟩:=bound a a s; omega
example : bill fee [0,4,2,0]=6 ∧ bill turn [0,4,2,0]=1 := by decide
