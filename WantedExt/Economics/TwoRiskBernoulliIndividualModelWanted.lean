/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.CDF
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance

open MeasureTheory ProbabilityTheory

namespace WantedExt.Economics.TwoRiskBernoulliIndividualModel

/-- The survival function, individual means and variances, and covariance of a two-risk
Bernoulli individual model. The positive benefits are independent and identically distributed,
and their vector is independent of the indicator vector. The indicators may be dependent.

All random variables are measurable, positivity and the zero-or-one indicator conditions
hold almost surely, and `MemLp B₁ 2 μ` expresses the finite-second-moment assumption.
Identical distribution gives the same mean, variance, and finite second moment for `B₂`.
The common distribution function is the CDF of the pushforward law of `B₁`.
Survival functions use strict exceedance; `barG₂` is the survival function of `B₁ + B₂`.
The six conclusions hold without requiring the individual loss variances to be positive.

Source: J. Cai and K. S. Tan, "Optimal retention for a stop-loss reinsurance under the VaR
and CTE risk measures", *ASTIN Bulletin* 37(1):93–112 (2007), Section 4.3, model (4.4)
and Example 4.3 (the source calls the joint probabilities `a`, `b`, `c`, `d`).
https://doi.org/10.2143/AST.37.1.2020800 -/
public theorem_wanted twoRiskBernoulliIndividualModel {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (B₁ B₂ I₁ I₂ : Ω → ℝ)
    (G : ℝ → ℝ) (m sSq p₁₁ p₁₀ p₀₁ p₀₀ : ℝ)
    (hB₁ : Measurable B₁) (hB₂ : Measurable B₂)
    (hI₁ : Measurable I₁) (hI₂ : Measurable I₂)
    (hB₁_pos : ∀ᵐ ω ∂μ, 0 < B₁ ω) (hB₂_pos : ∀ᵐ ω ∂μ, 0 < B₂ ω)
    (hI₁_values : ∀ᵐ ω ∂μ, I₁ ω = 0 ∨ I₁ ω = 1)
    (hI₂_values : ∀ᵐ ω ∂μ, I₂ ω = 0 ∨ I₂ ω = 1)
    (hB_indep : IndepFun B₁ B₂ μ)
    (hB_ident : IdentDistrib B₁ B₂ μ μ)
    (hBI_indep : IndepFun (fun ω => (B₁ ω, B₂ ω)) (fun ω => (I₁ ω, I₂ ω)) μ)
    (hB₁_sq : MemLp B₁ 2 μ)
    (hG : ∀ x : ℝ, G x = cdf (Measure.map B₁ μ) x)
    (hm : (∫ ω, B₁ ω ∂μ) = m) (hsSq : variance B₁ μ = sSq)
    (hp₁₁ : μ.real {ω | I₁ ω = 1 ∧ I₂ ω = 1} = p₁₁)
    (hp₁₀ : μ.real {ω | I₁ ω = 1 ∧ I₂ ω = 0} = p₁₀)
    (hp₀₁ : μ.real {ω | I₁ ω = 0 ∧ I₂ ω = 1} = p₀₁)
    (hp₀₀ : μ.real {ω | I₁ ω = 0 ∧ I₂ ω = 0} = p₀₀) :
    let X₁ : Ω → ℝ := fun ω => I₁ ω * B₁ ω
    let X₂ : Ω → ℝ := fun ω => I₂ ω * B₂ ω
    let X : Ω → ℝ := fun ω => X₁ ω + X₂ ω
    let barG : ℝ → ℝ := fun x => 1 - G x
    let barG₂ : ℝ → ℝ := fun x => μ.real {ω | x < B₁ ω + B₂ ω}
    (∀ x : ℝ, 0 ≤ x →
      μ.real {ω | x < X ω} = p₁₁ * barG₂ x + (p₁₀ + p₀₁) * barG x) ∧
    (∫ ω, X₁ ω ∂μ) = m * (p₁₁ + p₁₀) ∧
    (∫ ω, X₂ ω ∂μ) = m * (p₁₁ + p₀₁) ∧
    variance X₁ μ = (p₁₁ + p₁₀) * (sSq + m ^ 2 * (1 - p₁₁ - p₁₀)) ∧
    variance X₂ μ = (p₁₁ + p₀₁) * (sSq + m ^ 2 * (1 - p₁₁ - p₀₁)) ∧
    covariance X₁ X₂ μ = m ^ 2 * (p₁₁ - (p₁₁ + p₁₀) * (p₁₁ + p₀₁))

end WantedExt.Economics.TwoRiskBernoulliIndividualModel
