/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Probability.ConditionalProbability

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ProbabilityTheory

namespace WantedExt.Biology.AbsoluteRiskCompetingMortalityWanted

/-- The multivariate relative risk `exp (∑ k, β k * z k)` of a covariate vector `z` (genetic and
environmental risk factors and their interaction terms) with log hazard ratios `β`. -/
public noncomputable def relativeRisk {K : ℕ} (β z : Fin K → ℝ) : ℝ :=
  Real.exp (∑ k, β k * z k)

/-- The law `μ` conditioned on the at-risk event `{ω | a < τ ω}`, where `τ ω` is the age of the
first event (disease or death from other causes): `μ[|{ω | a < τ ω}]`, the normalised
restriction `(μ {ω | a < τ ω})⁻¹ • μ.restrict {ω | a < τ ω}`, which is the zero measure when
that event has measure `0` or `∞`. -/
public noncomputable def atRiskMeasure {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (τ : Ω → ℝ) (a : ℝ) : Measure Ω :=
  μ[|{ω | a < τ ω}]

/-- The law of the covariate vector `X` in the at-risk population at age `a`: the pushforward
`Measure.map X (atRiskMeasure ν τ a)` of `ν` conditioned on `{ω | a < τ ω}`; when `X` is not
almost everywhere measurable under that law, `Measure.map` gives the zero measure if the law
is zero and otherwise a point mass at an arbitrary point. -/
public noncomputable def atRiskCovariateLaw {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) (τ : Ω → ℝ) (X : Ω → Fin K → ℝ) (a : ℝ) :
    Measure (Fin K → ℝ) :=
  Measure.map X (atRiskMeasure ν τ a)

/-- **Competing-risk absolute risk from cause-specific hazards, with baseline calibration.**
For a person with covariates `z`, `μ` is the event law, `τ` is the age of the first disease or
other-cause death,
and `disease = true` marks disease as that first event. The disease hazard is proportional,
`I u w = I₀ u * relativeRisk β w` for every age `u` and covariate vector `w`, and the horizon
`s` is nonnegative. Only events through `a + s` matter;
no event by that age may be recorded by any larger value of `τ`. The two hazard-balance
assumptions express cause-specific incidence as hazard times the probability of remaining
free of both events, without an independence assumption. Nonnegative, interval-integrable
hazards, measurable observations, nonzero conditioning probabilities, and a finite relative
risk mean make the source's probabilities and integrals well-defined.

The conditional disease probability is the displayed absolute-risk integral, and survival
uses the sum of disease and mortality hazards. A unit increase in coordinate `k`, holding
the other coordinates fixed, multiplies the hazard by `exp (β k)`. For the underlying
population `ν`, the registry incidence is averaged after restricting to the at-risk set;
this yields both the population-incidence identity and recovery of the baseline hazard.

The last clause permits replacing the at-risk law by a chosen age-independent probability
law `F`, with calibration error controlled by its relative-risk mean error `ε`. In the
source this replacement is an approximation for relatively rare disease, fixed risk factors,
and modest disease and mortality effects. No quantitative threshold is supplied there, and
no exact age-invariance conclusion is asserted from those qualitative conditions.

Source: N. Chatterjee, J. Shi and M. García-Closas, "Developing and evaluating polygenic risk
prediction models for stratified disease prevention", Nature Reviews Genetics 17 (2016),
392–406, Box 1 and the absolute-risk estimation section, https://doi.org/10.1038/nrg.2016.27. -/
public theorem_wanted absoluteRisk_eq_integral_and_baseline_calibration
    {K : ℕ} {Ω Ωpop : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωpop]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : Measure Ωpop) [IsProbabilityMeasure ν]
    (τ : Ω → ℝ) (disease : Ω → Bool) (τpop : Ωpop → ℝ)
    (X : Ωpop → Fin K → ℝ) (β z : Fin K → ℝ)
    (I : ℝ → (Fin K → ℝ) → ℝ) (I₀ : ℝ → ℝ)
    (m : ℝ → (Fin K → ℝ) → ℝ) (Ibar a s : ℝ)
    (hs : 0 ≤ s) (hτ : Measurable τ) (hdisease : Measurable disease)
    (hτpop : Measurable τpop) (hX : Measurable X)
    (hci : μ {ω | a < τ ω} ≠ 0) (hciPop : ν {ω | a < τpop ω} ≠ 0)
    (hPH : ∀ u w, I u w = I₀ u * relativeRisk β w)
    (hI₀nonneg : ∀ u ∈ Icc a (a + s), 0 ≤ I₀ u)
    (hmnonneg : ∀ u ∈ Icc a (a + s), 0 ≤ m u z)
    (hI₀int : IntervalIntegrable I₀ volume a (a + s))
    (hmint : IntervalIntegrable (fun u => m u z) volume a (a + s))
    (hDisease : ∀ t ∈ Icc a (a + s),
      (atRiskMeasure μ τ a).real {ω | τ ω ≤ t ∧ disease ω = true} =
        ∫ u in a..t, I u z * (atRiskMeasure μ τ a).real {ω | u < τ ω})
    (hMortality : ∀ t ∈ Icc a (a + s),
      (atRiskMeasure μ τ a).real {ω | τ ω ≤ t ∧ disease ω = false} =
        ∫ u in a..t, m u z * (atRiskMeasure μ τ a).real {ω | u < τ ω})
    (hMean : Ibar = ∫ ω, I a (X ω) ∂atRiskMeasure ν τpop a)
    (hMoment : Integrable (relativeRisk β) (atRiskCovariateLaw ν τpop X a)) :
    (∀ u w k, I u (Function.update w k (w k + 1)) = I u w * Real.exp (β k)) ∧
    (∀ u ∈ Icc a (a + s),
      (atRiskMeasure μ τ a).real {ω | u < τ ω} =
        Real.exp (-(∫ v in a..u, I v z + m v z))) ∧
    ((atRiskMeasure μ τ a).real
        {ω | a ≤ τ ω ∧ τ ω ≤ a + s ∧ disease ω = true} =
      ∫ u in a..(a + s), I u z * Real.exp (-(∫ v in a..u, I v z + m v z))) ∧
    (Ibar = I₀ a * ∫ w, relativeRisk β w ∂atRiskCovariateLaw ν τpop X a) ∧
    (I₀ a = Ibar / (∫ w, relativeRisk β w ∂atRiskCovariateLaw ν τpop X a)) ∧
    (∀ (F : Measure (Fin K → ℝ)), IsProbabilityMeasure F →
      Integrable (relativeRisk β) F → ∀ ε : ℝ, 0 ≤ ε →
      |(∫ w, relativeRisk β w ∂atRiskCovariateLaw ν τpop X a) -
        (∫ w, relativeRisk β w ∂F)| ≤ ε →
      |Ibar - I₀ a * (∫ w, relativeRisk β w ∂F)| ≤ I₀ a * ε)

end WantedExt.Biology.AbsoluteRiskCompetingMortalityWanted
