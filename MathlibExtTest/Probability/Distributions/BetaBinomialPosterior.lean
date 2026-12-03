/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Distributions.BetaBinomialPosterior

/-!
# Tests for Beta–binomial conjugacy

Binomial masses of the kernel, including a clamped argument; the beta ratio as rising factorials;
the uniform-prior evidence `P(K = k) = 1 / (n + 1)`; a conjugate update `Beta(1, 1) → Beta(3, 2)`;
and the variance of two beta laws, which differs from the Bernoulli variance of the mean.
-/

open MeasureTheory ProbabilityTheory Set

namespace MathlibExtTest.Probability.Distributions.BetaBinomialPosterior

/-- `Bin(2, 1/2)` gives one success probability `2 · (1/2) · (1/2) = 1/2`. -/
example : binomialKernel 2 (1 / 2) {1} = ENNReal.ofReal (1 / 2) := by
  rw [binomialKernel_apply_singleton 2 1 (by norm_num)]
  norm_num

/-- More successes than trials have mass zero. -/
example : binomialKernel 2 (1 / 3) {3} = 0 := by
  rw [binomialKernel_apply_singleton 2 3 (by norm_num)]
  simp

/-- Clamping: an argument above `1` acts as success probability `1`. -/
example : binomialKernel 3 2 = binomial 3 1 := by
  change binomial 3 (projIcc 0 1 zero_le_one 2) = _
  rw [projIcc_of_right_le _ (by norm_num : (1 : ℝ) ≤ 2)]
  rfl

/-- `B(2, 2) / B(1, 1) = 1 · 1 / (2 · 3) = 1/6`. -/
example : beta (1 + ((1 : ℕ) : ℝ)) (1 + ((1 : ℕ) : ℝ)) / beta 1 1 = 1 / 6 := by
  rw [beta_add_nat_div_beta one_pos one_pos]
  simp [ascPochhammer_succ_eval]
  norm_num

/-- Under the uniform prior `Beta(1, 1)` the number of successes in `2` trials is uniform on
`{0, 1, 2}`: `P(K = 1) = 1/3`. -/
example : (betaMeasure 1 1 ⊗ₘ binomialKernel 2).snd {1} = ENNReal.ofReal (1 / 3) := by
  rw [snd_betaMeasure_compProd_binomialKernel_singleton one_pos one_pos]
  congr 1
  simp [betaBinomialPMF, ascPochhammer_succ_eval]
  norm_num

/-- The evidence of an impossible count is zero. -/
example : (betaMeasure 2 5 ⊗ₘ binomialKernel 2).snd {4} = 0 := by
  rw [snd_betaMeasure_compProd_binomialKernel_singleton (by norm_num) (by norm_num)]
  simp [betaBinomialPMF, Nat.choose_eq_zero_of_lt (by norm_num : 2 < 4)]

/-- Conjugate update: `2` successes in `3` trials turn `Beta(1, 1)` into `Beta(3, 2)`. -/
example : ((betaMeasure 1 1 ⊗ₘ binomialKernel 3)[|Prod.snd ⁻¹' {2}]).map Prod.fst =
    betaMeasure 3 2 := by
  rw [map_fst_cond_betaMeasure_compProd_binomialKernel one_pos one_pos (by norm_num)]
  norm_num

/-- `Var[Beta(1, 1)] = 1/12`, not the Bernoulli variance `1/4` of its mean `1/2`. -/
example : variance id (betaMeasure 1 1) = 1 / 12 ∧ variance id (betaMeasure 1 1) ≠ 1 / 4 := by
  rw [variance_id_betaMeasure one_pos one_pos]
  norm_num

/-- `Var[Beta(2, 3)] = 6 / (25 · 6) = 1/25`. -/
example : variance id (betaMeasure 2 3) = 1 / 25 := by
  rw [variance_id_betaMeasure (by norm_num) (by norm_num)]
  norm_num

end MathlibExtTest.Probability.Distributions.BetaBinomialPosterior
