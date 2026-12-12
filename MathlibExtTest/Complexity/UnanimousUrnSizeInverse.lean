/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.UnanimousUrnSizeInverse
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (m : Fin 2 → ℝ) (ok : ∀ i,2<m i)
    (pairs : ∀ i,m i*(m i-1)/(∑ j,m j*(m j-1))=(![1/3,2/3] : Fin 2 → ℝ) i)
    (triples : ∀ i,m i*(m i-1)*(m i-2)/(∑ j,m j*(m j-1)*(m j-2))=(![1/5,4/5] : Fin 2 → ℝ) i) :
    m 0=3 ∧ m 1=4 := by
  let n : Fin 2 → ℝ := ![3,4]
  have th := (unanimous_urn_size_inverse n m (by intro i; fin_cases i <;> norm_num [n]) ok).mp
  have a := th ⟨by funext i; dsimp only; rw [pairs i]; fin_cases i <;> norm_num [n,Fin.sum_univ_succ],
    by funext i; dsimp only; rw [triples i]; fin_cases i <;> norm_num [n,Fin.sum_univ_succ]⟩
  rcases a with eq|⟨flat,_⟩
  · rw [←eq]; norm_num [n]
  · have bad := flat 0 1; norm_num [n] at bad
