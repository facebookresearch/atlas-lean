/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TruncatedMarginRange
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example :
    let h : ℕ → ℝ := fun _ => 1/2
    ¬∃ (f g : ℕ → ℝ) (Z : ℝ),0<Z ∧ (∀ i≤1,0<f i ∧ 0<g i) ∧
      (∑ i∈range 2,f i)=1 ∧ (∑ i∈range 2,g i)=1 ∧
      ∀ i≤1,h i=f i*(∑ j∈range (i+1),g j)/Z ∧ h i=g i*(1-∑ j∈range i,f j)/Z := by
  intro h e
  have strict := (truncated_margin_range 1 h h (by simp [h]) (by simp [h])
    (by norm_num [h,sum_range_succ]) (by norm_num [h,sum_range_succ])).mp e 0 (by decide)
  simp at strict
