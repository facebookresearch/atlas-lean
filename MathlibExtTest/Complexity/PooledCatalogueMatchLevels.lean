/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.PooledCatalogueMatchLevels
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- These positive catalogues sample ten labels independently. Check the two
-- unconditioned source laws, pooled probabilities and match products directly.
example :
    let a : Fin 10 → ℚ := ![12,12,12,2,2,6,6,6,6,6]
    let b : Fin 10 → ℚ := ![2,2,2,12,12,8,8,8,8,8]
    (∑ i,a i/70)=1 ∧ (∑ i,b i/70)=1 ∧
      (∀ i,(a i+b i)/140=1/10 ∧ a i*b i=(if i.val<5 then 24 else 48)) ∧
      (∑ i,(a i/70)*(b i/70))=18/245 := by
  intro a b; refine ⟨?_,?_,?_,?_⟩
  · norm_num [a,Fin.sum_univ_succ]
  · norm_num [b,Fin.sum_univ_succ]
  · intro i; fin_cases i <;> norm_num [a,b]
  · norm_num [a,b,Fin.sum_univ_succ]

-- The ratios 1/(2j+1) alone already yield arbitrarily many distinct rates.
example : StrictMono (fun j : ℕ => (((2*(j:ℝ)+3)^2-1)/(2*(2*j+3)^2-1))) := by
  apply strictMono_nat_of_lt_succ; intro j; push_cast
  have p : 1<((2*(j:ℝ)+3)^2) := by nlinarith only [Nat.cast_nonneg (α := ℝ) j,sq_nonneg (j:ℝ)]
  have h : (2*(j:ℝ)+3)^2<(2*(j+1)+3)^2 := by nlinarith only [Nat.cast_nonneg (α := ℝ) j]
  apply (div_lt_div_iff₀ (by linarith only [p]) (by linarith only [p,h])).mpr; nlinarith only [h]
