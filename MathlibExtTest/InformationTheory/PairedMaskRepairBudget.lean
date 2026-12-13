/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.PairedMaskRepairBudget
import Mathlib.Tactic

open InformationTheory

-- At a one-tenth intact fraction, pure schedules coincide but the mixed schedule separates.
example : let same:=fun c u a b : ℝ=>(c+u*a,c+u*(2*a-a^2),c+2*u*b,c+2*u*(2*b-b^2))
    let mixed:=fun c u a b : ℝ=>c+u*(a+b-a*b)+u*b+(5-c-2*u)*a*b
    ∃ a b A B : ℝ, a∈Set.Ioo (0:ℝ) 1 ∧ A∈Set.Ioo (0:ℝ) 1 ∧
      same 0 1 a b=same (1/2) 2 A B ∧ mixed (1/2) 2 A B<mixed 0 1 a b := by
  intro same mixed; have h:=paired_mask_repair_budget (1/2) (by constructor <;> norm_num)
  have legal:=h.1; have law:=h.2 _ legal.1 _ legal.2.2.1 _ legal.2.1 _ legal.2.2.2
  have eq:=law.1.mpr ⟨rfl,rfl,rfl,rfl⟩
  exact ⟨_,_,_,_,legal.1,legal.2.1,eq,law.2 eq⟩
