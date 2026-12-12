/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.NormalizedRatioRepair
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example :
    let p : Fin 2 → ℝ := ![1/9,8/9]; let r : Fin 2 → ℝ := ![9/2,9/16]
    let ok := fun k (f : Fin 2 → ℝ) => 0<k ∧ Monotone f ∧ (∑ i,p i*f i)=1 ∧
      ∀ i,r i/k≤f i ∧ f i≤k*r i
    (∃ f,ok (9/2) f) ∧ ∀ k,(∃ f,ok k f) → 9/2≤k := by
  intro p r ok; let u := fun _ : Fin 2 => (1:ℝ)
  have e : ok (9/2) u := by
    refine ⟨by norm_num,monotone_const,by norm_num [p,u,Fin.sum_univ_succ],?_⟩
    intro i; fin_cases i <;> norm_num [r,u]
  have th := normalized_ratio_repair p r (by intro i; fin_cases i <;> norm_num [p])
    (by intro i; fin_cases i <;> norm_num [r])
  obtain ⟨f,pos,mono,one,band⟩ := th.2
  have ord := mono (by decide : (0:Fin 2)≤1); norm_num [p,Fin.sum_univ_succ] at one
  have bound := (div_le_iff₀ pos).mp (band 0).1
  have small : f 0≤1 := by linarith only [ord,one]
  refine ⟨⟨u,e⟩,fun k fit => ?_⟩; have lower := (th.1 k).mp fit
  have v := mul_le_mul_of_nonneg_right small pos.le; rw [one_mul] at v
  exact (show (9/2:ℝ)≤_ from bound.trans v).trans lower
