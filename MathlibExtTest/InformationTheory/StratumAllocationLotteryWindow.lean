/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.StratumAllocationLotteryWindow
import Mathlib.Tactic

open InformationTheory Set

-- With six readings, the lottery uses first-stratum counts two and three. It beats
-- every fixed positive count compatible with at least one reading in each stratum.
example : let R := fun p z : ℝ => p^2/z+(1-p)^2/(1-z)
    ∃ t∈Ioo (0:ℝ) 1,∀ k : ℕ,0<k → k<6 →
      max (t*R (2/7) (1/3)+(1-t)*R (2/7) (1/2)) (t*R (4/7) (1/3)+(1-t)*R (4/7) (1/2)) <
        max (R (2/7) (k/6)) (R (4/7) (k/6)) := by
  intro R
  have h := stratum_allocation_lottery_window (2/7) (4/7) (1/3) (1/2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨t,ti,all⟩ := h.mpr (by norm_num)
  refine ⟨t,ti,?_⟩; intro k lo hi; apply all
  · interval_cases k <;> constructor <;> norm_num
  · interval_cases k <;> norm_num
