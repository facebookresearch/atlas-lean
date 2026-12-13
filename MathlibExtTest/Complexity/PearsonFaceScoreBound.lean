/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.PearsonFaceScoreBound
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (u : Fin 3 → ℝ) (pos : ∀ i,0≤u i) (mass : u 0+u 1+u 2=3)
    (budget : (u 0)^2+(u 1)^2+(u 2)^2≤5) :
    u 1+2*u 2≤5 ∧ (u 1+2*u 2=5 ↔ u=![0,1,2]) := by
  let p := fun _ : Fin 3 => (1/3:ℝ); let x : Fin 3 → ℝ := ![-2,1,2]
  -- With cutoff zero, the active scores are one and two; their optimal ratios are one and two.
  have h := pearson_face_score_bound p x ({1,2}:Finset (Fin 3)) (by intro i; norm_num [p])
    (3/2) (by norm_num) ⟨1,by decide⟩ (by intro i hi; fin_cases i <;> norm_num [p,x] at *)
    (by intro i hi; fin_cases i <;> norm_num [p,x] at *)
  have z := h.2.2.2 u pos (by simp [p,Fin.sum_univ_succ]; linarith only [mass])
    (by norm_num [p,x,Fin.sum_univ_succ]; linarith only [budget])
  have bare : u 1+2*u 2≤5 := by
    have l : 0≤u 0 := pos 0
    nlinarith only [sq_nonneg (u 0),sq_nonneg (u 1-1),sq_nonneg (u 2-2),budget]
  refine ⟨bare,⟨?_,?_⟩⟩
  · intro eq; have h0 : u 0=0 := by nlinarith only [budget,eq,sq_nonneg (u 1-1),sq_nonneg (u 2-2),sq_nonneg (u 0)]
    have opt := z.2.2.mp (by norm_num [p,x,Fin.sum_univ_succ,h0]; linarith only [eq])
    rw [opt]; funext i; fin_cases i <;> norm_num [p,x]
  · rintro rfl; norm_num
