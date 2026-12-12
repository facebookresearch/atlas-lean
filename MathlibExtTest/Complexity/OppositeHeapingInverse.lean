/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.OppositeHeapingInverse
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

private def atTwo (a b : ℝ) (j : ℕ) : ℝ := if j=0 then a else if j=1 then b else 0

example :
    let fit := fun (y x d v : ℕ → ℝ) => v 0=0 ∧ ∀ j,
      0≤y j ∧ 0≤d j ∧ 0≤v (j+1) ∧ d j≤x j ∧ v (j+1)≤x j ∧
      atTwo 7 11 j=y j+d j ∧ atTwo 5 10 j=y j+v j ∧
      atTwo 4 0 j=x j-d j ∧ atTwo 3 4 j=x j-v (j+1)
    (∃ y x d v,fit y x d v) ∧ ∀ y x d v,fit y x d v → x 0=6 ∧ v 1=3 ∧ d 1=4 ∧ y 1=7 := by
  intro fit
  constructor
  · refine ⟨atTwo 5 7,atTwo 6 4,atTwo 2 4,atTwo 0 3,rfl,fun j => ?_⟩
    rcases j with _|j; · norm_num [atTwo]
    rcases j with _|j <;> norm_num [atTwo]
  · intro y x d v h
    have pos (a b : ℝ) (ha : 0≤a) (hb : 0≤b) j : 0≤atTwo a b j := by
      dsimp only [atTwo]; split_ifs <;> positivity
    have ans := (opposite_heaping_inverse (atTwo 7 11) (atTwo 4 0) (atTwo 5 10) (atTwo 3 4)
      (pos _ _ (by norm_num) le_rfl) (pos _ _ (by norm_num) (by norm_num))).2.2 y x d v h
    have a := ans 0; have b := ans 1; norm_num [atTwo] at a b
    exact ⟨a.2.2.2,b.1,b.2.1,b.2.2.1⟩
