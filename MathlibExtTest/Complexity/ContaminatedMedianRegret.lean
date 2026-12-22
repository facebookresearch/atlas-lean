/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ContaminatedMedianRegret
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example :
    let risk := fun (z t : ℝ) => (1/4)*|t|+(3/4)*|t-z|
    IsGreatest {v | ∃ u∈Set.Icc (0:ℝ) 1,∃ z∈Set.Icc (0:ℝ) 1,v=risk z (1/3)-risk z u} (1/3) := by
  intro risk
  obtain ⟨a,ha,b,hb,best,_,_,att,_⟩ := contaminated_median_regret (I := Unit) (fun _ => 1)
    (fun _ => 0) (by simp) 0 1 (3/4) zero_le_one (by constructor <;> norm_num)
  have left := (best 0 (by constructor <;> norm_num)).1
  have right := (best 1 (by constructor <;> norm_num)).2
  norm_num [abs_of_nonneg ha.1,abs_of_nonneg hb.1] at left right
  obtain rfl : a=0 := by linarith only [left,ha.1]
  obtain rfl : b=1 := by linarith only [right,hb.2]
  have h := att (1/3) (by constructor <;> norm_num)
  norm_num [risk] at h ⊢; exact h
