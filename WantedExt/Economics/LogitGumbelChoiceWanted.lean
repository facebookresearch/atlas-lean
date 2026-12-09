/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Distributions.Gumbel
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Independence.Basic

open MeasureTheory ProbabilityTheory BigOperators Real

public section

/-- **Logit choice probabilities from Gumbel shocks.** For a finite nonempty set `K` of
alternatives with values `v`, and independent shocks `ε` where each `ε k` has the Gumbel
distribution of scale `σ > 0` (that is, `cdf` of `ε k` equals `gumbelCDF 0 σ`), almost surely
`v + ε` has a unique maximizer, and the probability that `k` is that maximizer is the logit
formula `exp (v k / σ) / ∑ l, exp (v l / σ)`. Measurability of each `ε k` is supplied as a
standard hypothesis. Source: D. Acemoglu and P. D. Azar, "Endogenous production networks",
Econometrica 88(1):33-82, 2020, Appendix A (proof of Lemma 4), following Lemma 1 of
D. McFadden (1973), p. 79. -/
theorem_wanted logit_gumbel_choice
    {K : Type*} [Fintype K] [Nonempty K]
    (v : K → ℝ)
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ε : K → Ω → ℝ)
    (σ : ℝ) (hσ : 0 < σ)
    (hmeas : ∀ k, Measurable (ε k))
    (hindep : iIndepFun ε μ)
    (hdist : ∀ k x, cdf (μ.map (ε k)) x = gumbelCDF 0 σ x) :
    (∀ᵐ ω ∂μ, ∃! kstar, ∀ l, v l + ε l ω ≤ v kstar + ε kstar ω) ∧
    ∀ k, μ.real {ω | ∀ l, l ≠ k → v l + ε l ω < v k + ε k ω} =
      Real.exp (v k / σ) / ∑ l, Real.exp (v l / σ)

end
