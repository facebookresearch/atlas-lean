/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CoarsenedRootInterpolation
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example :
    let p : Fin 2 → ℝ := ![1/3,2/3]; let c : Fin 2 → ℝ := ![1/6,1/6]
    let R := fun t (w : Fin 2 → ℝ) i => (p i+2*t*w i+t^2*p i)/(1+2*t*(∑ j,w j)+t^2)
    ¬(∀ z>0,∀ i,R z c i=R z p i) := by
  intro p c R every; have pp i : 0<p i := by fin_cases i <;> norm_num [p]
  have root i : Real.sqrt (p i*p i)=p i := by rw [←pow_two,Real.sqrt_sq (pp i).le]
  have h := coarsened_root_interpolation p p c pp (by norm_num [p,Fin.sum_univ_succ])
    (by norm_num [p,Fin.sum_univ_succ]) (by intro i; fin_cases i <;> norm_num [c])
    (by intro i; rw [root]; fin_cases i <;> norm_num [p,c]) 2 (by norm_num) (by norm_num)
  have bad := h.2.1.mp (h.2.2.mp (by simpa only [root] using every))
  rcases bad with eq|⟨_,k,ratio⟩
  · have v := eq 0; change c 0=Real.sqrt (p 0*p 0) at v; rw [root] at v; norm_num [c,p] at v
  · have a := ratio 0; have b := ratio 1; norm_num [p,c] at a b; linarith only [a,b]
