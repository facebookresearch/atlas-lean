/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Optimization.BoundedQuadratic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum

/-! # Tests for a bounded concave quadratic -/

@[expose] public section

open ConcaveQuadratic Set

-- Zero marginal reward, an interior vertex, the upper threshold, and strict saturation.
example : boundedValue (0 : ℚ) 1 3 = 0 ∧ boundedValue (2 : ℚ) 1 3 = 1 ∧
    boundedValue (6 : ℚ) 1 3 = 9 ∧ boundedValue (8 : ℚ) 1 3 = 15 := by
  norm_num [boundedValue]

-- Clipping at zero prevents the positive payoff of an inadmissible negative vertex.
example : IsGreatest ((fun e : ℚ ↦ -2 * e - 3 * e ^ 2) '' Icc 0 4) 0 := by
  simpa [boundedValue] using isGreatest_image (a := (-2 : ℚ)) (c := 3) (u := 4)
    (by decide) (by decide)

-- Both bounds may coincide, even when the unconstrained vertex is positive.
example : IsGreatest ((fun e : ℚ ↦ 8 * e - e ^ 2) '' Icc 0 0) 0 := by
  simpa [boundedValue] using isGreatest_image (a := (8 : ℚ)) (c := 1) (u := 0)
    (by decide) (by decide)

-- A translated interval: the free vertex is 1, outside the feasible interval [2,5].
example (e : ℚ) (he : e ∈ Icc 2 5) (hne : e ≠ 2) : 2 * e - e ^ 2 < 0 := by
  have h := lt_at_projIcc (a := (2 : ℚ)) (c := 1) (by decide) (by decide : (2 : ℚ) ≤ 5) he
  norm_num [coe_projIcc] at h
  exact h hne
