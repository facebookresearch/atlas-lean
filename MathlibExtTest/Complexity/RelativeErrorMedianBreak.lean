/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.RelativeErrorMedianBreak
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (e : ℝ) (he : e∈Set.Ioo (0:ℝ) 1) :
    let R := fun z => (relativeGap z 1+relativeGap z 3)/2
    let C := fun z => (1-e)*R z+e*relativeGap z 9
    (∀ y>0,C 9≤C y) ↔ 4/9≤e := by
  intro R C; let x : Fin 2 → ℝ := ![1,3]
  have h := (relative_error_median_break (fun _ : Fin 2 => 1/2) x (by norm_num)
    (by intro i; fin_cases i <;> norm_num [x]) 9 (by intro i; fin_cases i <;> norm_num [x])).2 e he
  have sum z : (∑ i,(1/2:ℝ)*relativeGap z (x i))=R z := by simp [Fin.sum_univ_succ,R,x]; ring
  simp only [sum] at h; rw [show (∀ y>0,C 9≤C y) ↔ _ from h]
  constructor
  · intro ok; have last := ok 1; norm_num [R,x,relativeGap] at last; exact last
  · intro ok i; fin_cases i <;> norm_num [R,x,relativeGap] <;> linarith
