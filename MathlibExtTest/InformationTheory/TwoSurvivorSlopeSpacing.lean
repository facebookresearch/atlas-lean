/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.TwoSurvivorSlopeSpacing
import Mathlib.Tactic

open InformationTheory Finset Real

-- Variances 4, 5, 11 give adjacent standard deviations 3 and 4.
-- A worst-pair cap of seven therefore fixes the interior site at 3/7.
example (x : ℕ → ℝ) (x₀ : x 0=0) (x₂ : x 2=1) :
    let v := fun i : ℕ => if i=0 then (4:ℝ) else if i=1 then 5 else 11
    (∀ i j : ℕ,i<j → j≤2 → sqrt (v i+v j)≤7*(x j-x i)) → x 1=3/7 := by
  intro v ok
  have h := ((two_survivor_slope_spacing 2 (by decide) v (by
    intro i; dsimp only [v]; split_ifs <;> norm_num)).2.2.2 x 7 (by norm_num) x₀ x₂).2 ok
  have z := h.2.mp (by norm_num [v,sum_range_succ]) 0 (by decide)
  norm_num [v,x₀] at z; linarith only [z]
