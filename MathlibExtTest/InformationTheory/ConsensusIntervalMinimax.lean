/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ConsensusIntervalMinimax
import Mathlib.Tactic

open Finset InformationTheory

-- Either singleton report may be right. The minimax action three is not feasible;
-- underestimation costs three times as much as overestimation.
example : let l := fun b : Bool => if b then (4:ℝ) else 0
    let F := {x : ℝ | 1 ≤ (univ.filter fun i => l i ≤ x ∧ x ≤ l i).card}
    F.Nonempty ∧ ∀ d : ℝ, max (3*(4-d)) d=3 ↔ d=3 := by
  intro l F
  have has (i : Bool) : l i ∈ F := card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,le_rfl,le_rfl⟩⟩
  obtain ⟨i,j,lo,hi,best⟩ := consensus_interval_minimax l l 1 (by decide) 3 1
    (by norm_num) (by norm_num) ⟨_,has false⟩
  have left : l i=0 := by have a := lo.2 (has false); cases i <;> norm_num [l] at *
  have right : l j=4 := by have a := hi.2 (has true); cases j <;> norm_num [l] at *
  refine ⟨⟨_,has false⟩,?_⟩
  intro d; have h := (best d).2.2; rw [left,right] at h; norm_num at h; exact h
