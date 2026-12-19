/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TwoPairSelectorRates
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (x y a b : ℝ) (hx : x∈Set.Icc (0:ℝ) 1) (hy : y∈Set.Icc (0:ℝ) 1) :
    x+a*x*(1-x)=11/32 → x+b*x*(1-x)=5/32 →
      y+a*y*(1-y)=27/32 → y+b*y*(1-y)=21/32 →
      x=1/4 ∧ y=3/4 ∧ a=1/2 ∧ b= -(1/2) := by
  intro h i j k; let F : Fin 2 → ℝ := ![1/4,3/4]; let G : Fin 2 → ℝ := ![x,y]
  have z := two_pair_selector_rates F G (by intro r; fin_cases r; exact hx; exact hy)
    (1/2) (-(1/2)) a b (by norm_num) 0 1 (by norm_num [F]) (by norm_num [F]) (by norm_num [F])
  obtain ⟨eq,v,w⟩ := z.mp (by
    intro r; fin_cases r <;> norm_num [F,G] <;> constructor <;> linarith only [h,i,j,k])
  exact ⟨(congrFun eq 0).symm,(congrFun eq 1).symm,v.symm,w.symm⟩
