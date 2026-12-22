/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TernaryProjectiveOddsCenter
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (r : ℝ) :
    let a : Fin 3 → ℝ := ![2,-1,-1]; let b : Fin 3 → ℝ := ![-1,2,-1]
    let c : Fin 3 → ℝ := ![-1,-1,2]
    (∃ x y z : ℝ,x+y+z=0 ∧ ∀ i,|x-a i|≤r ∧ |y-b i|≤r ∧ |z-c i|≤r) ↔ 2≤r := by
  intro a b c
  have t := (ternary_projective_odds_center a b c (by intro i; fin_cases i <;> norm_num [a,b,c])).1.1
  have feasible := (t 2).mp ⟨0,0,0,by norm_num,by intro i; fin_cases i <;> norm_num [a,b,c]⟩
  constructor
  · rintro ⟨x,y,z,sum,h⟩
    have u := (abs_le.mp (h 0).1).1; have v := (abs_le.mp (h 1).2.1).1
    have w := (abs_le.mp (h 2).2.2).1
    norm_num [a] at u; norm_num [b] at v; norm_num [c] at w; linarith only [u,v,w,sum]
  · intro h; exact (t r).mpr (feasible.trans h)
