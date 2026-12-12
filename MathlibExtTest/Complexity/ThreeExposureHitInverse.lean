/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ThreeExposureHitInverse
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example :
    let x : Fin 3 → ℝ := ![1/8,1/4,1/2]; let y : Fin 3 → ℝ := ![7/20,1/2,4/5]
    let w : Fin 3 → ℝ := fun _ => 1; let v := fun i => (1-x i)/(1-y i)
    let H := fun (w x : Fin 3 → ℝ) (k : ℕ) i => w i*(1-(x i)^k)/(∑ l,w l*(1-(x l)^k))
    H w x 1=H v y 1 ∧ H w x 2=H v y 2 ∧ H w x 4≠H v y 4 := by
  intro x y w v H
  have z := three_exposure_hit_inverse w v x y (by intro i; norm_num [w])
    (by intro i; fin_cases i <;> norm_num [v,x,y]) (by intro i; fin_cases i <;> norm_num [x])
    (by intro i; fin_cases i <;> norm_num [y]) 0 1 2 (by norm_num [x]) (by norm_num [x])
  have a : H w x 1=H v y 1 := by funext i; fin_cases i <;> norm_num [H,w,v,x,y,Fin.sum_univ_succ]
  have b : H w x 2=H v y 2 := by funext i; fin_cases i <;> norm_num [H,w,v,x,y,Fin.sum_univ_succ]
  refine ⟨a,b,fun e => ?_⟩; have bad := congrFun (z.mp ⟨a,b,e⟩).1 0; norm_num [x,y] at bad
