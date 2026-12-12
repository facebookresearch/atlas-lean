/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.NoisySingleFlipMinimax
import Mathlib.Tactic

open InformationTheory

-- At crossover probability one quarter, both endpoints are worst for the optimal
-- rule. Always guessing one half is worse: minimax risk is 3/16, not 1/4.
example : let q := fun p : ℝ => 1/2+(1/2)*(p-1/2)
    let R := fun x y p => (1-q p)*(x-p)^2+q p*(y-p)^2
    IsLeast {z : ℝ | ∃ x y, ∀ p ∈ Set.Icc (0:ℝ) 1, R x y p ≤ z} (3/16) ∧
      R (1/4) (3/4) 0 = 3/16 ∧ R (1/4) (3/4) (1/2) < 3/16 := by
  intro q R
  have h := (noisy_single_flip_minimax (1/2) ⟨by norm_num,by norm_num⟩).1
  have val : (if 2*(1/2:ℝ)^2 ≤ 1 then (1-(1/2:ℝ)^2)/4 else 1/(16*(1/2:ℝ)^2)) = 3/16 := by norm_num
  change IsLeast _ (if 2*(1/2:ℝ)^2 ≤ 1 then (1-(1/2:ℝ)^2)/4 else 1/(16*(1/2:ℝ)^2)) at h
  rw [val] at h
  exact ⟨h,by norm_num [q,R],by norm_num [q,R]⟩
