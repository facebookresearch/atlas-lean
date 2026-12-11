/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.SelectiveBitFisherInformation
import Mathlib.Tactic

open InformationTheory

-- At bias 1/3 a total reporting probability of 1/6 yields information 9/5.
-- Splitting those reports equally between the labels cannot attain it.
example : let F := fun x : ℝ => x/(1/3)^2 + (1/6-x)/(1-1/3)^2 +
      ((1/6-x)/(1-1/3)-x/(1/3))^2/(1-1/6)
    IsGreatest (F '' Set.Icc 0 (1/6)) (9/5) ∧ F (1/12) < 9/5 := by
  intro F
  have h := selective_bit_fisher_information (1/3) (1/6) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have top : (1/6:ℝ)/((1/3)^2*(1-1/6)) = 9/5 := by norm_num
  have good := h.1; rw [top] at good
  have heq := (h.2 (1/12) ⟨by norm_num,by norm_num⟩).2; rw [top] at heq
  refine ⟨good,lt_of_le_of_ne (good.2 ⟨1/12,⟨by norm_num,by norm_num⟩,rfl⟩) ?_⟩
  intro e; have := heq.mp e; norm_num at this
