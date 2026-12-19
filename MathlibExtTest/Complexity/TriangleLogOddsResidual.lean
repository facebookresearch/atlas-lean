/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TriangleLogOddsResidual
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (r : Fin 3 → ℝ) :
    let a : Fin 3 → Fin 3 → ℝ := ![![0,1,-1],![-1,0,1],![1,-1,0]]
    (∑ i, (1/3:ℝ)*(∑ j,(1/3:ℝ)*(a i j-r i+r j)^2)) ≥ 2/3 := by
  intro a; let p := fun _ : Fin 3 => (1/3:ℝ)
  have anti (i j : Fin 3) : a i j= -a j i := by fin_cases i <;> fin_cases j <;> norm_num [a]
  obtain ⟨_,_,gap,_⟩ := triangle_log_odds_residual p a (by simp [p])
    (by norm_num [p,Fin.sum_univ_succ]) anti
  have z := gap r
  let s := fun i => ∑ j,p j*a i j
  have sz i : s i=0 := by fin_cases i <;> norm_num [s,p,a,Fin.sum_univ_succ]
  change (∑ i,p i*(∑ j,p j*(a i j-r i+r j)^2))-(∑ i,p i*(∑ j,p j*(a i j-s i+s j)^2))=
    2*∑ i,p i*((r i-s i)-(∑ j,p j*(r j-s j)))^2 at z
  simp_rw [sz] at z
  have nn := Finset.sum_nonneg (s := univ) (fun i _ => mul_nonneg (by norm_num : (0:ℝ)≤1/3)
    (sq_nonneg (r i-(∑ j,p j*r j))))
  have base : (∑ i,p i*∑ j,p j*(a i j)^2)=2/3 := by norm_num [p,a,Fin.sum_univ_succ]
  simp only [sub_zero,add_zero,base] at z; linarith only [nn,z]
