/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Distributions.BinomialTypeBound

open ProbabilityTheory MathlibExt.InformationTheory
open scoped ENNReal

namespace MathlibExtTest.Probability.Distributions.BinomialTypeBound

private noncomputable abbrev half : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩

/-- The extended form at the endpoint $p = 0$ with no success: both sides equal one. -/
example (n : ℕ) (hn : 1 ≤ n) :
    ENNReal.ofReal ((n.choose 0 : ℝ) * ((0 : unitInterval) : ℝ) ^ 0 *
        (1 - ((0 : unitInterval) : ℝ)) ^ (n - 0)) ≤
      EReal.exp (-(((n : ℝ≥0∞) * binaryRelativeEntropy 0 0 : ℝ≥0∞) : EReal)) :=
  ofReal_choose_mul_pow_mul_pow_le_exp_neg_binaryRelativeEntropy hn (Nat.zero_le n) 0 0 (by simp)

/-- The extended form at the endpoint $p = 0$ with one success in two trials: the divergence is
infinite, so the right side is $\exp(-\infty) = 0$. -/
example : ENNReal.ofReal (((2 : ℕ).choose 1 : ℝ) * ((0 : unitInterval) : ℝ) ^ 1 *
        (1 - ((0 : unitInterval) : ℝ)) ^ (2 - 1)) ≤
      EReal.exp (-((((2 : ℕ) : ℝ≥0∞) * binaryRelativeEntropy half 0 : ℝ≥0∞) : EReal)) :=
  ofReal_choose_mul_pow_mul_pow_le_exp_neg_binaryRelativeEntropy (by norm_num) (by norm_num) 0
    half (by norm_num [half])

example :
    EReal.exp (-((((2 : ℕ) : ℝ≥0∞) * binaryRelativeEntropy half 0 : ℝ≥0∞) : EReal)) = 0 := by
  have htop : binaryRelativeEntropy half 0 = ∞ :=
    (binaryRelativeEntropy_eq_top_iff half 0).mpr
      (.inl ⟨rfl, fun h => (by norm_num : (1 / 2 : ℝ) ≠ 0) (congrArg Subtype.val h)⟩)
  have h2 : ((2 : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by norm_num)
  rw [htop, ENNReal.mul_top h2, EReal.coe_ennreal_top, EReal.neg_top, EReal.exp_bot]

/--
info: 'ProbabilityTheory.ofReal_choose_mul_pow_mul_pow_le_exp_neg_binaryRelativeEntropy' depends
on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ofReal_choose_mul_pow_mul_pow_le_exp_neg_binaryRelativeEntropy

end MathlibExtTest.Probability.Distributions.BinomialTypeBound
