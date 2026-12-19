/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ReverseSmallSetExponentOptimum
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

example : IsGLB ((fun r : ℝ => 1/(1-r)+1/(1-(1/2)^2/r)) '' Set.Ioo ((1/2:ℝ)^2) 1) 4 := by
  have h := (reverse_small_set_exponent_optimum (1/2) 1 1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).1
  norm_num at h ⊢; exact h

-- One zero threshold, `(a, b) = (0, 1)` at `ρ = 1/2`: infimum `4/3`, never attained.
example : IsGLB ((fun r : ℝ => 0 ^ 2 / (1 - r) + 1 ^ 2 / (1 - (1 / 2) ^ 2 / r)) ''
    Set.Ioo ((1 / 2 : ℝ) ^ 2) 1) (4 / 3) := by
  have h := (reverse_small_set_exponent_optimum (1 / 2) 0 1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).1
  norm_num at h ⊢; exact h

example : ∀ r ∈ Set.Ioo ((1 / 2 : ℝ) ^ 2) 1,
    (4 / 3 : ℝ) < 0 ^ 2 / (1 - r) + 1 ^ 2 / (1 - (1 / 2) ^ 2 / r) := by
  have h := (reverse_small_set_exponent_optimum (1 / 2) 0 1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).2.2.2 (Or.inl ⟨rfl, by norm_num⟩)
  norm_num at h ⊢; exact h

-- One zero threshold, `(a, b) = (1, 0)` at `ρ = 1/2`: infimum `4/3`, never attained.
example : IsGLB ((fun r : ℝ => 1 ^ 2 / (1 - r) + 0 ^ 2 / (1 - (1 / 2) ^ 2 / r)) ''
    Set.Ioo ((1 / 2 : ℝ) ^ 2) 1) (4 / 3) := by
  have h := (reverse_small_set_exponent_optimum (1 / 2) 1 0 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).1
  norm_num at h ⊢; exact h

example : ∀ r ∈ Set.Ioo ((1 / 2 : ℝ) ^ 2) 1,
    (4 / 3 : ℝ) < 1 ^ 2 / (1 - r) + 0 ^ 2 / (1 - (1 / 2) ^ 2 / r) := by
  have h := (reverse_small_set_exponent_optimum (1 / 2) 1 0 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).2.2.2 (Or.inr ⟨by norm_num, rfl⟩)
  norm_num at h ⊢; exact h

-- Both thresholds zero: every interior point attains the infimum, through the equality
-- criterion of the theorem.
example : ∀ r ∈ Set.Ioo ((1 / 2 : ℝ) ^ 2) 1,
    (0 : ℝ) ^ 2 / (1 - r) + 0 ^ 2 / (1 - (1 / 2) ^ 2 / r) =
      (0 ^ 2 + 2 * (1 / 2) * 0 * 0 + 0 ^ 2) / (1 - (1 / 2) ^ 2) := fun r hr =>
  ((reverse_small_set_exponent_optimum (1 / 2) 0 0 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).2.1 r hr).mpr (by ring)

-- `(a, b) = (1, 2)` at `ρ = 1/2`: the infimum `28/3` is attained at `r = 5/8`.
example : (5 / 8 : ℝ) ∈ Set.Ioo ((1 / 2 : ℝ) ^ 2) 1 ∧
    (1 : ℝ) ^ 2 / (1 - 5 / 8) + 2 ^ 2 / (1 - (1 / 2) ^ 2 / (5 / 8)) = 28 / 3 := by
  have h := (reverse_small_set_exponent_optimum (1 / 2) 1 2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).2.2.1 (by norm_num) (by norm_num)
  norm_num at h ⊢
