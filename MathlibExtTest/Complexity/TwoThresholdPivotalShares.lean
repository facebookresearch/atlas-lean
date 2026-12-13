/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TwoThresholdPivotalShares
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (q : Fin 3 → ℝ) (hq : ∀ i,q i∈Set.Ioo (0:ℝ) 1) :
    let x := fun i => (1-q i)⁻¹; let y := fun i => x i*(∑ j∈univ.erase i,q j/(1-q j))
    (∀ i,x i/(∑ j,x j)=(![12/29,9/29,8/29] : Fin 3 → ℝ) i) →
    (∀ i,y i/(∑ j,y j)=(![5/17,6/17,6/17] : Fin 3 → ℝ) i) → q=![1/2,1/3,1/4] := by
  intro x y one two; let p : Fin 3 → ℝ := ![1/2,1/3,1/4]
  have h := (two_threshold_pivotal_shares (by decide) q p hq (by
    intro i; fin_cases i <;> constructor <;> norm_num [p])).mp
  rcases h ⟨by funext i; trans (![12/29,9/29,8/29] : Fin 3 → ℝ) i; · exact one i
               fin_cases i <;> norm_num [p,Fin.sum_univ_succ],
    by funext i; trans (![5/17,6/17,6/17] : Fin 3 → ℝ) i; · exact two i
       fin_cases i <;> norm_num [p,Fin.sum_univ_succ,Finset.sum_erase_eq_sub]⟩ with eq|⟨_,flat⟩
  · exact eq
  · have v := flat 0 1; norm_num [p] at v
