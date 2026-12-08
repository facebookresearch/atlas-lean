/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.StatisticalGenetics.GenomicPrediction
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

@[expose] public section

open MeasureTheory ProbabilityTheory
open MathlibExt.Biology.StatisticalGenetics.GenomicPrediction

namespace WantedExt.Biology.PointNormalPosteriorMeanWanted

/-- Joint point-normal prior for causal status and marker effect: with probability `p`,
the marker is causal with effect `N(0, h² / (M p))`; otherwise its effect is zero. -/
noncomputable def pointNormalPrior (M : ℕ) (h2 p : ℝ) : Measure (Bool × ℝ) :=
  ENNReal.ofReal p •
      (gaussianReal 0 (Real.toNNReal (h2 / ((M : ℝ) * p)))).map (fun b => (true, b)) +
    ENNReal.ofReal (1 - p) • Measure.dirac (false, 0)

/-- For natural numbers `M` and `N` and reals `h²`, `p` and `b`, the number
`p φ(b; h²/(M p) + 1/N) / (p φ(b; h²/(M p) + 1/N) + (1 - p) φ(b; 1/N))`, where `φ(·; v)` is
the `N(0, v)` density, `h²/(M p)` is the slab variance and `1/N` the approximating sampling
variance. Vilhjálmsson et al. (2015, Appendix A, Equation A1) give it as the posterior
probability that a marker with marginal effect estimate `b` is causal. -/
noncomputable def posteriorCausalProbability (M N : ℕ) (h2 p b : ℝ) : ℝ :=
  let slabDensity := gaussianPDFReal 0
    (Real.toNNReal (h2 / ((M : ℝ) * p) + 1 / (N : ℝ))) b
  let spikeDensity := gaussianPDFReal 0 (Real.toNNReal (1 / (N : ℝ))) b
  p * slabDensity / (p * slabDensity + (1 - p) * spikeDensity)

/-- **Posterior mean marker effect under a point-normal prior without linkage
disequilibrium.** For `M > 0` standardized, mutually unlinked markers, `N > 0` training
individuals, SNP heritability `0 < h² ≤ 1` and causal fraction `0 < p ≤ 1`, the
posterior causal probability is `posteriorCausalProbability M N h² p β̃ᵢ`, and
the posterior mean effect is `(1 + M p / (N h²))⁻¹` times that probability times `β̃ᵢ`.
At `p = 1`, the probability is one and the mean is `(1 + M / (N h²))⁻¹ β̃ᵢ`.

The standardized effect-estimate convention is the prerequisite `PRSModel`, with
`β̃ᵢ = D.betaHat i = D.beta i + D.err i` and `D.s2 = 1 / N`. The joint prior records
a latent causal indicator, independently across markers. Centered Gaussian errors
of variance `1 / N`, independent of causal status and effect, express the likelihood
`β̃ᵢ | βᵢ ~ N(βᵢ, 1 / N)`; the marker triples are independent. This uses the page's
large-`M` variance approximation, rather than `(1 - h² / M) / N`.

Random variables are assumed measurable on a probability space. Conditional causal
probability is the conditional expectation of the causal indicator. Both conditional
identities are almost-everywhere equalities, as required for conditional expectations.

Source: B. J. Vilhjálmsson, J. Yang, H. K. Finucane, et al., “Modeling Linkage
Disequilibrium Increases Accuracy of Polygenic Risk Scores”, American Journal of
Human Genetics 97 (2015), 576–592, Appendix A.
https://doi.org/10.1016/j.ajhg.2015.09.001 -/
theorem_wanted posteriorMean_eq_pointNormal
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (M N : ℕ) (D : PRSModel μ M) (p : ℝ) (causal : Fin M → Ω → Bool)
    (hM : 0 < M) (hN : 0 < N) (hh2 : 0 < D.h2 ∧ D.h2 ≤ 1)
    (hp : 0 < p ∧ p ≤ 1) (hs2 : D.s2 = 1 / (N : ℝ))
    (hMeasurable : ∀ i, Measurable (fun ω => (causal i ω, D.beta i ω, D.err i ω)))
    (hPrior : ∀ i, HasLaw (fun ω => (causal i ω, D.beta i ω))
      (pointNormalPrior M D.h2 p) μ)
    (hError : ∀ i, HasLaw (D.err i) (gaussianReal 0 (Real.toNNReal (1 / (N : ℝ)))) μ)
    (hErrorIndependent : ∀ i, IndepFun (D.err i) (fun ω => (causal i ω, D.beta i ω)) μ)
    (hMarkersIndependent : iIndepFun
      (fun i ω => (causal i ω, D.beta i ω, D.err i ω)) μ) :
    ∀ i : Fin M,
      (μ[fun ω => if causal i ω then (1 : ℝ) else 0 |
          MeasurableSpace.comap (D.betaHat i) inferInstance] =ᵐ[μ]
        fun ω => posteriorCausalProbability M N D.h2 p (D.betaHat i ω)) ∧
      (μ[D.beta i | MeasurableSpace.comap (D.betaHat i) inferInstance] =ᵐ[μ]
        fun ω => (1 + (M : ℝ) * p / ((N : ℝ) * D.h2))⁻¹ *
          posteriorCausalProbability M N D.h2 p (D.betaHat i ω) * D.betaHat i ω) ∧
      (p = 1 →
        (∀ b : ℝ, posteriorCausalProbability M N D.h2 p b = 1) ∧
        (μ[D.beta i | MeasurableSpace.comap (D.betaHat i) inferInstance] =ᵐ[μ]
          fun ω => (1 + (M : ℝ) / ((N : ℝ) * D.h2))⁻¹ * D.betaHat i ω))

end WantedExt.Biology.PointNormalPosteriorMeanWanted
