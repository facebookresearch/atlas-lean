/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.StatusWaitVariancePlateau
import Mathlib.Tactic

open InformationTheory Set

-- Services of one and five with equal probabilities and mean interval four:
-- the greatest eight-times-average-age saving is three, not the full variance four.
example : let area := fun d w : ℝ => ((d*(w+1)+(w+1)^2/2)+(d*(w+5)+(w+5)^2/2))/2
    let age := fun x y : ℝ => (area 1 x+area 5 y)/8
    IsGreatest {z : ℝ | ∃ x≥0,∃ y≥0,(x+y)/2=1 ∧ z=8*(age 1 1-age x y)} 3 := by
  intro area age
  have h := (status_wait_variance_plateau 1 5 (1/2) 4 (by norm_num) (by norm_num)
    (by constructor <;> norm_num) (by norm_num)).1
  convert h using 1
  · ext z; dsimp only [Set.mem_ofPred_eq,area,age]; ring_nf
  · norm_num
