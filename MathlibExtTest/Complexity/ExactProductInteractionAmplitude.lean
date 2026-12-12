/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ExactProductInteractionAmplitude
import Mathlib.Tactic.NormNum

open MathlibExt.Probability Finset
open scoped BigOperators

example {I Ω : Type*} [Fintype I] [DecidableEq I] [Fintype Ω] [DecidableEq Ω]
    (p : I → Ω → ℝ) (nn : ∀ i a, 0 ≤ p i a) (one : ∀ i, ∑ a, p i a = 1) (x : I → Ω)
    (j : I) (hj : p j (x j) = 1) (f : (I → Ω) → ℝ) (h : ∀ y, |f y| ≤ 1) :
    (∑ y, (∏ i, ((if x i = y i then (1:ℝ) else 0) - p i (y i))) * f y) = 0 := by
  have H := (exact_product_interaction_amplitude p nn one x).1.2 ⟨f,h,rfl⟩
  have z : (∏ i, 2*(1-p i (x i))) = 0 := prod_eq_zero (mem_univ j) (by rw [hj]; norm_num)
  rw [z] at H; exact abs_eq_zero.mp (H.antisymm (abs_nonneg _))
