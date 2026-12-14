/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Geometry.MagicConfigurations.HalfWeightCorners

/-! # Tests for the three half-weight corners step

The lemma reads the four weights cyclically, so the tests pin which three sums it takes and
which one it concludes, and show that all three are needed and that positivity is not.
-/

open MathlibExt.Geometry.MagicConfigurations

namespace MathlibExtTest.Geometry.MagicConfigurations.HalfWeightCornersTests

/-- With the weights `1/8, 3/8, 1/8, 3/8` the lemma concludes about `w₄ + w₁`, which is
`3/8 + 1/8`, and not about either diagonal pair. -/
private example : (3 / 8 : ℝ) + 1 / 8 = 1 / 2 :=
  add_eq_half_of_three_half_corners (w₁ := 1 / 8) (w₂ := 3 / 8) (w₃ := 1 / 8) (w₄ := 3 / 8)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-- The conclusion is about the fourth corner, `w₄ + w₁`, not about any other pair: with
`w₁ = 1/8` and `w₃ = 1/8` the two diagonals' sums are `1/4`, not `1/2`. -/
private example : ¬ ((1 / 8 : ℝ) + 1 / 8 = 1 / 2) := by norm_num

/-- Positivity is not used: the conclusion holds for weights that are not all positive. -/
private example {w₁ w₂ w₃ w₄ : ℝ} (h₁₂ : w₁ + w₂ = 1 / 2) (h₂₃ : w₂ + w₃ = 1 / 2)
    (h₃₄ : w₃ + w₄ = 1 / 2) : w₄ + w₁ = 1 / 2 := by linarith

private example : (-1 : ℝ) + 3 / 2 = 1 / 2 ∧ (3 / 2 : ℝ) + (-1) = 1 / 2 := by norm_num

/-- All three hypotheses are needed. Dropping the first leaves `w₄ + w₁` free: the weights
`w₁ = 0, w₂ = 1/4, w₃ = 1/4, w₄ = 1/4` satisfy the second and third and not the conclusion. -/
private example : (1 / 4 : ℝ) + 1 / 4 = 1 / 2 ∧ (1 / 4 : ℝ) + 1 / 4 = 1 / 2 ∧
    ¬ ((1 / 4 : ℝ) + 0 = 1 / 2) := by norm_num

/-- Dropping the second: `w₁ = 1/4, w₂ = 1/4, w₃ = 0, w₄ = 1/2` satisfy the first and third
and not the conclusion. -/
private example : (1 / 4 : ℝ) + 1 / 4 = 1 / 2 ∧ (0 : ℝ) + 1 / 2 = 1 / 2 ∧
    ¬ ((1 / 2 : ℝ) + 1 / 4 = 1 / 2) := by norm_num

/-- Dropping the third: `w₁ = 1/4, w₂ = 1/4, w₃ = 1/4, w₄ = 0` satisfy the first and second
and not the conclusion. -/
private example : (1 / 4 : ℝ) + 1 / 4 = 1 / 2 ∧ (1 / 4 : ℝ) + 1 / 4 = 1 / 2 ∧
    ¬ ((0 : ℝ) + 1 / 4 = 1 / 2) := by norm_num

/-- The step the proof turns on: the first two hypotheses say the opposite sides `w₁` and `w₃`
are equal. -/
private example {w₁ w₂ w₃ : ℝ} (h₁₂ : w₁ + w₂ = 1 / 2) (h₂₃ : w₂ + w₃ = 1 / 2) : w₁ = w₃ := by
  linarith

end MathlibExtTest.Geometry.MagicConfigurations.HalfWeightCornersTests
