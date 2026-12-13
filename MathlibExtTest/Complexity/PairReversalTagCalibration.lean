/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.PairReversalTagCalibration
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example :
    let a : Fin 3 → ℝ := ![1/2,1/4,1/4]; let b : Fin 3 → ℝ := ![1/4,5/12,1/3]
    let L := fun (p q : Fin 3 → ℝ) r i => (1-r)*p i+r*q i
    let fit := fun (p q : Fin 3 → ℝ) r => r∈Set.Ico (0:ℝ) (1/2) ∧ (∀ i,0≤p i ∧ 0≤q i) ∧
      (∑ i,p i)=1 ∧ (∑ i,q i)=1 ∧ L p q r=a ∧ L q p r=b ∧ (∑ i,p i*q i)=23/96
    (∃ p q r,fit p q r) ∧ ∀ p q r,fit p q r → r=1/4 ∧ p 0=5/8 := by
  intro a b L fit
  have h := pair_reversal_tag_calibration a b (23/96) (by norm_num [a,Fin.sum_univ_succ])
    (by norm_num [b,Fin.sum_univ_succ]) 0 (by norm_num [a,b])
  refine ⟨h.1.mpr ⟨?_,?_⟩,?_⟩
  · norm_num [a,b,Fin.sum_univ_succ]
  · intro i; fin_cases i <;> norm_num [a,b,Fin.sum_univ_succ]
  · intro p q r good; obtain ⟨z,u,_⟩ := h.2 p q r good; have v := u 0
    norm_num [a,b,Fin.sum_univ_succ] at z v; exact ⟨by linarith only [z],v⟩
