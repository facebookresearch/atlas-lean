/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.PolyaUrn
import Mathlib.Tactic

@[expose] public section

open Finset ProbabilityTheory

namespace MathlibExtTest.Probability.Distributions.PolyaUrn

/-- One blue and one white ball, one step: two or one blue balls, each with probability `1/2`. -/
example : polyaUrnReal 1 1 1 1 = 1 / 2 := by norm_num [polyaUrnReal]

example : polyaUrnReal 1 1 1 2 = 1 / 2 := by norm_num [polyaUrnReal]

/-- After two steps the number of blue balls is uniform on `{1, 2, 3}`. -/
example : polyaUrnReal 1 1 2 1 = 1 / 3 := by norm_num [polyaUrnReal]

example : polyaUrnReal 1 1 2 2 = 1 / 3 := by norm_num [polyaUrnReal]

example : polyaUrnReal 1 1 2 3 = 1 / 3 := by norm_num [polyaUrnReal]

/-- One blue and two white balls, one step: the blue count stays at `1` with probability
`2/3`. -/
example : polyaUrnReal 1 2 1 1 = 2 / 3 := by norm_num [polyaUrnReal]

/-- The mean and the mixed moment for `b = 1`, `w = 2`, `t = 1`: `E B = 4/3`,
`E[B (4 - B)] = 1 · 2 · 4 · 5 / (3 · 4) = 10/3`. -/
example : ∑ k ∈ range (1 + 1 + 1), (k : ℝ) * polyaUrnReal 1 2 1 k = 4 / 3 := by
  rw [sum_mul_polyaUrnReal (by norm_num)]; norm_num

example : ∑ k ∈ range (1 + 1 + 1), (k : ℝ) * ((1 + 2 + 1 : ℕ) - k) * polyaUrnReal 1 2 1 k =
    10 / 3 := by
  rw [sum_mul_sub_mul_polyaUrnReal (by norm_num)]; norm_num

/-- Out of the support the probability is `0`. -/
example : polyaUrnReal 1 2 1 3 = 0 := polyaUrnReal_eq_zero_of_lt (by norm_num)

/-- An urn of one colour keeps it. -/
example : polyaUrnReal 0 3 2 0 = 1 := by rw [polyaUrnReal_zero_left (by norm_num)]; simp

example : polyaUrnReal 2 0 3 5 = 1 := by rw [polyaUrnReal_zero_right (by norm_num)]; simp

/-- Averaging over the mixed compositions of an urn of `3` balls, one step: the weight
`(3 - 1) / (3 + 1 - 1) = 2/3` at each of the counts `1, 2, 3`. -/
example : ∑ b ∈ Ioo 0 3, polyaUrnReal b (3 - b) 1 2 = 2 / 3 := by
  rw [sum_Ioo_polyaUrnReal (by norm_num)]; norm_num

example : ∑ b ∈ Ioo 0 3, polyaUrnReal b (3 - b) 1 3 = 2 / 3 := by
  rw [sum_Ioo_polyaUrnReal (by norm_num)]; norm_num

/-- The same by direct computation: `1/3` from `b = 1` and `1/3` from `b = 2`. -/
example : polyaUrnReal 1 2 1 2 + polyaUrnReal 2 1 1 2 = 2 / 3 := by
  norm_num [polyaUrnReal]

/-- One blue and two white balls, two steps: three blue balls with probability
`C(2 + 2 - 2 - 1, 0) / C(4, 2) = 1/6`. -/
example : polyaUrnReal 1 2 2 3 = 1 / 6 := by
  have h := polyaUrnReal_one_left_mul_choose (w := 2) (by norm_num) 2 2 le_rfl
  norm_num [Nat.choose] at h
  linarith

example : polyaUrnReal 1 2 2 3 = 1 / 6 := by norm_num [polyaUrnReal]

/-- The urn law is beta-binomial (`polyaUrnReal_eq_betaBinomialPMF`): from one blue and two white
balls, two blue balls after two steps are one blue draw in two trials, with probability
`C(2, 1) · 1 · 2 / (3 · 4) = 1/3`. -/
example : polyaUrnReal 1 2 2 2 = betaBinomialPMF 2 1 2 1 := by
  rw [polyaUrnReal_eq_betaBinomialPMF (by norm_num)]
  norm_num

example : polyaUrnReal 1 2 2 2 = 1 / 3 := by norm_num [polyaUrnReal]

example : betaBinomialPMF 2 1 2 1 = 1 / 3 := by
  norm_num [betaBinomialPMF, ascPochhammer_succ_eval]

end MathlibExtTest.Probability.Distributions.PolyaUrn
