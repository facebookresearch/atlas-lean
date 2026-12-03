/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Moments.Variance
public import MathlibExt.Probability.Distributions.NegativeBinomialSplitting

import MathlibExt.Probability.Distributions.BetaMeasurable
import MathlibExt.Probability.Distributions.BetaMoments
import Mathlib.Tactic.FieldSimp

/-!
# Variance of the beta law and beta-function ratios

For shape parameters `α, β > 0`, Mathlib's beta law `betaMeasure α β` has density
`x ^ (α - 1) (1 - x) ^ (β - 1) / B(α, β)` on `(0, 1)`, where `B(x, y) = Γ(x) Γ(y) / Γ(x + y)` is the
beta function `ProbabilityTheory.beta`. Write `x⁽ᵐ⁾ = x (x + 1) ⋯ (x + m - 1)` for the rising
factorial (`ascPochhammer`). This file proves:

* `B(α + k, β + m) / B(α, β) = α⁽ᵏ⁾ β⁽ᵐ⁾ / (α + β)⁽ᵏ⁺ᵐ⁾` for natural `k, m`;
* hence `C(n, k) B(α + k, β + (n - k)) / B(α, β)`, the probability of `k` successes in `n` binomial
  trials whose success probability has the law `Beta(α, β)`, is the beta-binomial mass
  `betaBinomialPMF n α β k = C(n, k) α⁽ᵏ⁾ β⁽ⁿ⁻ᵏ⁾ / (α + β)⁽ⁿ⁾` (with natural subtraction;
  both vanish for `k > n`);
* every power of the identity is integrable against `Beta(α, β)`, and the variance of the beta
  law is `α β / ((α + β) ^ 2 (α + β + 1))`.

Outside `α, β > 0` the beta law is not a probability measure and no claim is made.

## Main results

* `ProbabilityTheory.beta_add_nat_div_beta`
* `ProbabilityTheory.choose_mul_beta_div_beta_eq_betaBinomialPMF`
* `ProbabilityTheory.memLp_id_betaMeasure`
* `ProbabilityTheory.variance_id_betaMeasure`

## References

* N. L. Johnson, S. Kotz and N. Balakrishnan, *Continuous Univariate Distributions*, vol. 2,
  2nd ed., Wiley (1995), ch. 25 (moments of the beta distribution).
* N. L. Johnson, A. W. Kemp and S. Kotz, *Univariate Discrete Distributions*, 3rd ed., Wiley
  (2005), ch. 6 (the beta-binomial distribution).
-/

@[expose] public section

open MeasureTheory Polynomial
open scoped ENNReal

namespace ProbabilityTheory

/-- `B(α + k, β) = B(α, β) α⁽ᵏ⁾ / (α + β)⁽ᵏ⁾` for `α, β > 0`. -/
private lemma beta_add_nat_left {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (k : ℕ) :
    beta (α + k) β =
      beta α β * (ascPochhammer ℝ k).eval α / (ascPochhammer ℝ k).eval (α + β) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : 0 < α + k := by positivity
    rw [Nat.cast_succ, ← add_assoc, beta_add_one_left hk hβ, ih, ascPochhammer_succ_eval,
      ascPochhammer_succ_eval]
    have h1 := (ascPochhammer_pos k (α + β) (by positivity)).ne'
    have h2 : α + k + β ≠ 0 := by positivity
    have h3 : α + β + k ≠ 0 := by positivity
    field_simp
    ring

/-- `B(α, β + m) = B(α, β) β⁽ᵐ⁾ / (α + β)⁽ᵐ⁾` for `α, β > 0`. -/
private lemma beta_add_nat_right {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (m : ℕ) :
    beta α (β + m) =
      beta α β * (ascPochhammer ℝ m).eval β / (ascPochhammer ℝ m).eval (α + β) := by
  rw [beta_comm, beta_add_nat_left hβ hα, beta_comm, add_comm β α]

/-- **Beta-function ratio as rising factorials.** For `α, β > 0` and natural `k, m`,
`B(α + k, β + m) / B(α, β) = α⁽ᵏ⁾ β⁽ᵐ⁾ / (α + β)⁽ᵏ⁺ᵐ⁾`, with the rising factorial
`x⁽ʲ⁾ = x (x + 1) ⋯ (x + j - 1)`. -/
theorem beta_add_nat_div_beta {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (k m : ℕ) :
    beta (α + k) (β + m) / beta α β =
      (ascPochhammer ℝ k).eval α * (ascPochhammer ℝ m).eval β /
        (ascPochhammer ℝ (k + m)).eval (α + β) := by
  have hk : 0 < α + k := by positivity
  rw [beta_add_nat_right hk hβ, beta_add_nat_left hα hβ]
  have hmul : (ascPochhammer ℝ (k + m)).eval (α + β) =
      (ascPochhammer ℝ k).eval (α + β) * (ascPochhammer ℝ m).eval (α + β + k) := by
    rw [← ascPochhammer_mul, eval_mul, eval_comp, eval_add, eval_X, eval_natCast]
  rw [hmul, show α + k + β = α + β + k by ring]
  have h0 := (beta_pos hα hβ).ne'
  have h1 := (ascPochhammer_pos k (α + β) (by positivity)).ne'
  have h2 := (ascPochhammer_pos m (α + β + k) (by positivity)).ne'
  field_simp

/-- **Beta-function form of the beta-binomial mass.** For `α, β > 0` and natural `n, k`,
`C(n, k) B(α + k, β + (n - k)) / B(α, β) = C(n, k) α⁽ᵏ⁾ β⁽ⁿ⁻ᵏ⁾ / (α + β)⁽ⁿ⁾`, which is
`betaBinomialPMF n α β k`, with natural subtraction `n - k` (both sides vanish for `k > n`, where
`C(n, k) = 0`). -/
theorem choose_mul_beta_div_beta_eq_betaBinomialPMF {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (n k : ℕ) :
    (n.choose k : ℝ) * (beta (α + k) (β + (n - k : ℕ)) / beta α β) = betaBinomialPMF n α β k := by
  by_cases hk : k ≤ n
  · rw [beta_add_nat_div_beta hα hβ, Nat.add_sub_cancel' hk, betaBinomialPMF]
    ring
  · simp [betaBinomialPMF, Nat.choose_eq_zero_of_lt (not_le.mp hk)]

/-- For `α, β > 0` and every exponent `p`, the identity is in `Lᵖ(Beta(α, β))`: the law is carried
by `(0, 1)`. -/
theorem memLp_id_betaMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (p : ℝ≥0∞) :
    MemLp id p (betaMeasure α β) := by
  have := isProbabilityMeasureBeta hα hβ
  refine MemLp.of_bound measurable_id.aestronglyMeasurable 1 ?_
  filter_upwards [ae_mem_Ioo_betaMeasure α β] with x hx
  rw [id, Real.norm_eq_abs, abs_le]
  constructor <;> linarith [hx.1, hx.2]

/-- **Variance of the beta law.** For `α, β > 0`, a random variable `X ~ Beta(α, β)` has
`Var[X] = α β / ((α + β) ^ 2 (α + β + 1))`. -/
theorem variance_id_betaMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    variance id (betaMeasure α β) = α * β / ((α + β) ^ 2 * (α + β + 1)) := by
  have := isProbabilityMeasureBeta hα hβ
  rw [variance_eq_sub (memLp_id_betaMeasure hα hβ 2)]
  simp only [Pi.pow_apply, id_eq]
  rw [integral_sq_betaMeasure hα hβ, integral_id_betaMeasure hα hβ]
  have h1 : α + β ≠ 0 := by positivity
  have h2 : α + β + 1 ≠ 0 := by positivity
  field_simp
  ring

end ProbabilityTheory
