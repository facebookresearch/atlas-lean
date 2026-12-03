/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.PoissonRateMLE
import Mathlib.Tactic.NormNum

/-! # Regressions for the maximum likelihood estimate of a Poisson rate -/

set_option autoImplicit false

open Real Set
open scoped NNReal
open MathlibExt.Probability.Statistics.PoissonLikelihood

namespace MathlibExtTest.Probability.Statistics.PoissonRateMLE

/-- The joint law of two independent Poisson counts gives a pair of counts the product of their
likelihoods (`pi_poissonMeasure_real_singleton` with `Fin.prod_univ_two`). -/
example (μ₁ μ₂ : ℝ≥0) (X₁ X₂ : ℕ) :
    (MeasureTheory.Measure.pi fun i => ProbabilityTheory.poissonMeasure (![μ₁, μ₂] i)).real
        {![X₁, X₂]} = poissonLik μ₁ X₁ * poissonLik μ₂ X₂ := by
  rw [pi_poissonMeasure_real_singleton, Fin.prod_univ_two]
  rfl

/-- For `n = 1` the kernel bound is Mathlib's `t e^{-t} ≤ e^{-1}`. -/
example {t : ℝ} (ht : 0 ≤ t) : t * exp (-t) ≤ exp (-1) := by
  simpa [mul_comm] using exp_neg_mul_pow_le 1 ht

/-- Three cases over an exposure of `2`: the rate `3 / 2` maximizes the likelihood. -/
example : IsMaxOn (fun r : ℝ => poissonLik (r * 2) 3) (Ici 0) (3 / 2) :=
  (isMaxOn_poissonLik_mul_iff (by norm_num) 3 (by norm_num)).mpr (by norm_num)

/-- ... and the rate `1` does not. -/
example : ¬ IsMaxOn (fun r : ℝ => poissonLik (r * 2) 3) (Ici 0) 1 := by
  rw [isMaxOn_poissonLik_mul_iff (by norm_num) 3 (by norm_num)]
  norm_num

/-- The likelihood at the rate `1` is strictly below its value at `3 / 2`. -/
example : poissonLik (1 * 2) 3 < poissonLik ((3 : ℕ) / 2 * 2) 3 :=
  poissonLik_mul_lt (by norm_num) 3 (by norm_num) (by norm_num)

/-- No case: the only maximizer of the kernel over `r ≥ 0` is the boundary rate `0`. -/
example : {r ∈ Ici (0 : ℝ) | IsMaxOn (fun r : ℝ => exp (-(r * 5)) * (r * 5) ^ 0) (Ici 0) r} =
    {0} := by
  rw [sep_isMaxOn_exp_neg_mul_pow (by norm_num) 0]
  norm_num

/-- No case: among positive rates the likelihood has no maximizer. -/
example : ¬ ∃ r ∈ Ioi (0 : ℝ), IsMaxOn (fun r : ℝ => poissonLik (r * 5) 0) (Ioi 0) r := by
  rw [exists_isMaxOn_poissonLik_mul_Ioi_iff (by norm_num)]
  exact lt_irrefl 0

/-- One case: among positive rates the rate `1 / 5` is a maximizer. -/
example : ∃ r ∈ Ioi (0 : ℝ), IsMaxOn (fun r : ℝ => poissonLik (r * 5) 1) (Ioi 0) r :=
  (exists_isMaxOn_poissonLik_mul_Ioi_iff (by norm_num) 1).mpr one_pos

end MathlibExtTest.Probability.Statistics.PoissonRateMLE
