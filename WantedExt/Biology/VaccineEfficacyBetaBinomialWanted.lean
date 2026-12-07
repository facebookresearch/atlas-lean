/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.VaccineEfficacy
public import MathlibExt.Probability.Distributions.Multinomial
public import CSLibExt.MachineLearning.Bayesian.BetaBinomial
public import Mathlib.Probability.CDF

/-!
# Beta-binomial posterior for vaccine efficacy
-/

@[expose] public section

namespace WantedExt.Biology.VaccineEfficacyBetaBinomialWanted

open MeasureTheory ProbabilityTheory Set
open Cslib.MachineLearning.Bayesian
open Domains.Biology.Epidemiology.VaccineEfficacy

/-- For a surveillance-time ratio `r > 0` and a vaccine efficacy `v < 1`, the probability
`r (1 - v) / (1 + r (1 - v))` that a case falls in the vaccine arm, given the total number of
cases. The same formula is used for all real `r`, `v`, with `x / 0 = 0`. -/
noncomputable def binomialProbability (r v : ℝ) : ℝ :=
  r * (1 - v) / (1 + r * (1 - v))

/-- For `r > 0` and `θ ∈ (0, 1)`, the vaccine efficacy `1 - θ / (r (1 - θ))`, the efficacy
whose vaccine-arm case probability `binomialProbability r` is `θ`. The same formula is used for
all real `r`, `θ`, with `x / 0 = 0`. -/
noncomputable def efficacyOfBinomialProbability (r θ : ℝ) : ℝ :=
  1 - θ / (r * (1 - θ))

/-- **Beta-binomial posterior for vaccine efficacy.** Independent Poisson case counts with
positive incidence rates `rv`, `rp` and positive surveillance times `Tv`, `Tp`, conditioned on
the total `n`, give a binomial vaccine-arm count with success probability
`θ = r * (1 - VE) / (1 + r * (1 - VE))`, where `r = Tv / Tp` and
`VE = vaccineEfficacy rv rp`. The nuisance incidence rate cancels.

For `r > 0`, this parameter map is a strictly decreasing bijection from `(-∞, 1)` to
`(0, 1)`, with decreasing inverse `g θ = 1 - θ / (r * (1 - θ))`.
A `Beta(a, b)` prior with `a, b > 0`, after `x ≤ n` vaccine-arm cases, has posterior
`Beta(a + x, b + (n - x))`. Its efficacy posterior is the image measure under `g`.
For every `v₀ < 1`, its probability of efficacy strictly above `v₀` equals the posterior
probability of `θ` strictly below `binomialProbability r v₀`. Interior quantiles reverse
order: the unique `θ` with posterior CDF value `1 - p` maps to an efficacy with CDF value `p`,
for `0 < p < 1`. Quantiles are expressed using CDF equalities for these continuous laws.

Measurability of the counts and a probability measure on their sample space are explicit
conditions of the Poisson model; `x ≤ n` ensures the observation has positive evidence.
The conditional law and posterior use the models of `hasLaw_cond_binomial` and
`posterior_binomialKernel_betaMeasure`.

Source: F. P. Polack, S. J. Thomas, N. Kitchin et al., "Safety and Efficacy of the BNT162b2
mRNA Covid-19 Vaccine", New England Journal of Medicine 383 (2020), 2603–2615,
https://doi.org/10.1056/NEJMoa2034577, "Statistical Analysis" and Table 2 footnotes. -/
theorem_wanted vaccine_efficacy_beta_binomial_posterior
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Xv Xp : Ω → ℕ) (rv rp Tv Tp a b : ℝ)
    (hrv : 0 < rv) (hrp : 0 < rp) (hTv : 0 < Tv) (hTp : 0 < Tp)
    (hXv : Measurable Xv) (hXp : Measurable Xp)
    (hPv : HasLaw Xv (poissonMeasure (Real.toNNReal (rv * Tv))) P)
    (hPp : HasLaw Xp (poissonMeasure (Real.toNNReal (rp * Tp))) P)
    (hindep : IndepFun Xv Xp P) (ha : 0 < a) (hb : 0 < b)
    (n x : ℕ) (hx : x ≤ n) :
    haveI := isProbabilityMeasureBeta ha hb
    let r := Tv / Tp
    let VE := vaccineEfficacy rv rp
    let θ := binomialProbability r VE
    let πθ := ((binomialKernel n)†(betaMeasure a b)) x
    let πVE := Measure.map (efficacyOfBinomialProbability r) πθ
    0 < r ∧ VE < 1 ∧ θ ∈ Ioo 0 1 ∧
    θ = (rv * Tv) / (rv * Tv + rp * Tp) ∧
    HasLaw Xv (binomialKernel n θ) (cond P {ω | Xv ω + Xp ω = n}) ∧
    StrictAntiOn (binomialProbability r) (Iio 1) ∧
    BijOn (binomialProbability r) (Iio 1) (Ioo 0 1) ∧
    StrictAntiOn (efficacyOfBinomialProbability r) (Ioo 0 1) ∧
    (∀ v : ℝ, v < 1 →
      efficacyOfBinomialProbability r (binomialProbability r v) = v) ∧
    (∀ t : ℝ, t ∈ Ioo 0 1 →
      efficacyOfBinomialProbability r t < 1 ∧
      binomialProbability r (efficacyOfBinomialProbability r t) = t) ∧
    πθ = betaMeasure (a + x) (b + (n - x : ℕ)) ∧
    πVE = Measure.map (efficacyOfBinomialProbability r)
      (betaMeasure (a + x) (b + (n - x : ℕ))) ∧
    (∀ v₀ : ℝ, v₀ < 1 → πVE (Ioi v₀) = πθ (Iio (binomialProbability r v₀))) ∧
    (∀ p : ℝ, p ∈ Ioo 0 1 → ∃! q : ℝ, q ∈ Ioo 0 1 ∧ cdf πθ q = 1 - p) ∧
    (∀ p q : ℝ, p ∈ Ioo 0 1 → q ∈ Ioo 0 1 →
      (cdf πθ q = 1 - p ↔ cdf πVE (efficacyOfBinomialProbability r q) = p))

end WantedExt.Biology.VaccineEfficacyBetaBinomialWanted
