/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.OppositeExtremaTiePenalty
import Mathlib.Tactic

open InformationTheory

-- At spans one and four a half-unit guarantee is possible off the diagonal;
-- not even a full unit can be guaranteed if ties are retained.
example : let fit := fun θ z w : ℝ =>
      (|z-θ-1/2|≤2 ∧ |w-θ+2|≤1/2) ∨ (|z-θ+1/2|≤2 ∧ |w-θ-2|≤1/2)
    (∃ f : ℝ → ℝ → ℝ,∀ θ z w,z≠w → fit θ z w → |f z w-θ|≤1/2) ∧
      ¬∃ f : ℝ → ℝ → ℝ,∀ θ z w,fit θ z w → |f z w-θ|≤1 := by
  intro fit
  obtain ⟨full,off⟩ := opposite_extrema_tie_penalty 1 4 (by norm_num) (by norm_num)
  constructor
  · obtain ⟨g,ok⟩ := off.1; refine ⟨g,?_⟩; intro θ z w ne occ
    apply ok θ z w ne; simpa only [fit,show (4:ℝ)/2=2 by norm_num] using occ
  · rintro ⟨g,h⟩
    have le : (4-1:ℝ)/2≤1 := by
      apply full.2; refine ⟨g,?_⟩; intro θ z w _ occ
      exact h θ z w (by simpa only [show (4:ℝ)/2=2 by norm_num] using occ)
    norm_num at le
