/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.MonotoneSelectionTwoCuts
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (d : ℝ) :
    (∀ w : Fin 3 → ℝ,(∀ i,0≤w i) → (∑ i,w i)=1 → w 0+w 1/2=1/4 →
      d*w 1≤1/4-(w 0-w 1)) ↔ d≤3/2 := by
  let p : Fin 2 → ℝ := fun _ => 1/2; let x : Fin 2 → ℝ := ![4,-2]
  have v := ((monotone_selection_two_cuts 1 p x (1/4) 2 0)
    (by norm_num [p,Fin.sum_univ_succ]) (by norm_num [p,Fin.sum_univ_succ])).2 d
  constructor
  · intro bound; have h := v.mp (by
      rintro w ⟨pw,norm,cov⟩; have z := bound w pw norm (by
        norm_num [p,Fin.sum_univ_succ] at cov; linarith only [cov])
      norm_num [p,x,Fin.sum_univ_succ] at *; linarith only [z]) 1 (by decide) (by decide)
    norm_num [p,x,Fin.sum_univ_succ] at h; linarith only [h]
  · intro lim w pw norm cov; have h := v.mpr (by
      intro i il ih; fin_cases i <;> norm_num [p,x,Fin.sum_univ_succ] at *; linarith) w
      ⟨pw,norm,by norm_num [p,Fin.sum_univ_succ]; linarith only [cov]⟩
    norm_num [p,x,Fin.sum_univ_succ] at h; linarith only [h]
