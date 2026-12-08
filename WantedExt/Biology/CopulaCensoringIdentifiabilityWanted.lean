/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Statistics.Survival.CopulaCensoring

/-! # Identifiability of parametric copula models for dependent censoring -/

@[expose] public section

namespace WantedExt.Biology.CopulaCensoringIdentifiabilityWanted

open MeasureTheory ProbabilityTheory Set Filter Topology MathlibExt.Probability
open MathlibExt.Probability.Statistics.CountingProcess.ContinuousTime
open scoped ENNReal

/-- For a family of functions `h p : ℝ → ℝ` indexed by `p : P`: for every `p`, `h p t` has a finite
limit `l₀ p` as `t → 0` from the right and a finite limit `lTop p` as `t → ∞`; the values `l₀ p`
over all `p` have a greatest element `m₀`, the values `lTop p` have a greatest element `mTop`,
and `min m₀ mTop = 0`. The parameter type can be a product of spaces. -/
def EndpointMaxCondition {P : Type*} (h : P → ℝ → ℝ) : Prop :=
  ∃ l₀ lTop : P → ℝ, ∃ m₀ mTop : ℝ,
    (∀ p, Tendsto (h p) (𝓝[>] (0 : ℝ)) (𝓝 (l₀ p)) ∧
      Tendsto (h p) atTop (𝓝 (lTop p))) ∧
    IsGreatest (range l₀) m₀ ∧ IsGreatest (range lTop) mTop ∧ min m₀ mTop = 0

/-- **Identifiability under copula-dependent censoring.** In the joint-density setting of
`copula_dependent_censoring_observed_density`, let the two marginal laws and the copula
belong to parametric families. Assume (C1): at each of zero and infinity, the ratio of
two marginal densities tends to one if and only if their marginal parameters agree,
for both margins. Assume (C2a) and (C2b): for each conditional copula distribution,
the minimum of the two endpoint maxima of its limits over all parameter triples is zero.
Then the law of `(Y, Δ) = (min(T, C), 1{T ≤ C})`, equivalently its density up to equality
almost everywhere, identifies both marginal parameters. It also identifies the copula
parameter whenever the copula family restricted to the entire nonnegative-time
marginal-CDF curve is injectively parameterized, with the marginal parameters fixed.

Times are nonnegative, as in the source's Section 2, and the limit at zero is from the
right. The density hypotheses include their pointwise interpretation as derivatives
of the marginal CDFs on positive times, making explicit the differentiability used in
the source's density formulas and tail-ratio argument. This fixes density representatives
without requiring strict positivity everywhere. Joint absolute continuity and continuous
copula partial derivatives are the hypotheses of the observed-density prerequisite.
`EndpointMaxCondition` explicitly supplies the limits and attained maxima in (C2).
Copula-parameter injectivity is an additional hypothesis.
In (C1), a density ratio is taken to be zero wherever its denominator is zero.

Source: C. Czado and I. Van Keilegom, "Dependent censoring based on parametric copulas",
Biometrika 110 (2023), 721–738, https://doi.org/10.1093/biomet/asac067, Section 2,
Theorem 3.1 and its Appendix proof; also the open-access preprint arXiv:2104.06872.
The source states the copula-parameter conclusion without the injectivity hypothesis;
the source does not prove that clause in the form stated here. -/
public theorem_wanted copula_dependent_censoring_identifiability
    {Θ ΘT ΘC : Type*}
    (μT : ΘT → Measure ℝ) (μC : ΘC → Measure ℝ)
    (μ : Θ → ΘT → ΘC → Measure (ℝ × ℝ))
    [∀ θT, IsProbabilityMeasure (μT θT)]
    [∀ θC, IsProbabilityMeasure (μC θC)]
    [∀ θ θT θC, IsProbabilityMeasure (μ θ θT θC)]
    (fT : ΘT → ℝ → ℝ) (fC : ΘC → ℝ → ℝ)
    (𝒞 : Θ → ℝ → ℝ → ℝ)
    (hT_nonneg : ∀ θT t, 0 ≤ fT θT t)
    (hC_nonneg : ∀ θC t, 0 ≤ fC θC t)
    (hT_measurable : ∀ θT, Measurable (fT θT))
    (hC_measurable : ∀ θC, Measurable (fC θC))
    (hT_density : ∀ θT, μT θT = volume.withDensity (fun t => ENNReal.ofReal (fT θT t)))
    (hC_density : ∀ θC, μC θC = volume.withDensity (fun t => ENNReal.ofReal (fC θC t)))
    (hT_support : ∀ θT, μT θT (Iio 0) = 0)
    (hC_support : ∀ θC, μC θC (Iio 0) = 0)
    (hT_deriv : ∀ θT t, 0 < t → HasDerivAt (cdf (μT θT)) (fT θT t) t)
    (hC_deriv : ∀ θC t, 0 < t → HasDerivAt (cdf (μC θC)) (fC θC t) t)
    (h_margins : ∀ θ θT θC, (μ θ θT θC).fst = μT θT ∧ (μ θ θT θC).snd = μC θC)
    (h_joint_density : ∀ θ θT θC, μ θ θT θC ≪ volume)
    (h_copula : ∀ θ, IsCopula (𝒞 θ))
    (h_joint_cdf : ∀ θ θT θC t c,
      (μ θ θT θC).real (Iic t ×ˢ Iic c) = 𝒞 θ (cdf (μT θT) t) (cdf (μC θC) c))
    (h_diff_left : ∀ θ, ∀ u ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Ioo (0 : ℝ) 1,
      DifferentiableAt ℝ (fun u' => 𝒞 θ u' v) u)
    (h_diff_right : ∀ θ, ∀ u ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Ioo (0 : ℝ) 1,
      DifferentiableAt ℝ (fun v' => 𝒞 θ u v') v)
    (h_cont_left : ∀ θ,
      ContinuousOn (fun p : ℝ × ℝ => deriv (fun u => 𝒞 θ u p.2) p.1)
        (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1))
    (h_cont_right : ∀ θ,
      ContinuousOn (fun p : ℝ × ℝ => deriv (fun v => 𝒞 θ p.1 v) p.2)
        (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1))
    (hC1T : ∀ θT₁ θT₂,
      (Tendsto (fun t => fT θT₁ t / fT θT₂ t) (𝓝[>] (0 : ℝ)) (𝓝 1) ↔ θT₁ = θT₂) ∧
      (Tendsto (fun t => fT θT₁ t / fT θT₂ t) atTop (𝓝 1) ↔ θT₁ = θT₂))
    (hC1C : ∀ θC₁ θC₂,
      (Tendsto (fun t => fC θC₁ t / fC θC₂ t) (𝓝[>] (0 : ℝ)) (𝓝 1) ↔ θC₁ = θC₂) ∧
      (Tendsto (fun t => fC θC₁ t / fC θC₂ t) atTop (𝓝 1) ↔ θC₁ = θC₂))
    (hC2a : EndpointMaxCondition (fun p : Θ × ΘT × ΘC => fun t =>
      deriv (fun v => 𝒞 p.1 (cdf (μT p.2.1) t) v) (cdf (μC p.2.2) t)))
    (hC2b : EndpointMaxCondition (fun p : Θ × ΘT × ΘC => fun t =>
      deriv (fun u => 𝒞 p.1 u (cdf (μC p.2.2) t)) (cdf (μT p.2.1) t)))
    (θ₁ θ₂ : Θ) (θT₁ θT₂ : ΘT) (θC₁ θC₂ : ΘC)
    (hobs : jointCensoredObsLaw (μ θ₁ θT₁ θC₁) = jointCensoredObsLaw (μ θ₂ θT₂ θC₂)) :
    θT₁ = θT₂ ∧ θC₁ = θC₂ ∧
      (Function.Injective (fun θ => fun t : Ici (0 : ℝ) =>
        𝒞 θ (cdf (μT θT₁) t) (cdf (μC θC₁) t)) → θ₁ = θ₂)

end WantedExt.Biology.CopulaCensoringIdentifiabilityWanted
