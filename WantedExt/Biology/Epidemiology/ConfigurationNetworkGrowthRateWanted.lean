/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.ConfigurationNetworkGrowthRate
public import Mathlib.Probability.Distributions.Exponential

/-!
# The Lotka–Euler equation for SIR epidemics on configuration networks

Statements about the model of
`Domains.Biology.Epidemiology.ConfigurationNetworkGrowthRate`: an SIR epidemic on a
configuration-model network with degree law `ν`, where an infected individual draws a random
infectivity profile `Λ` (law `μ`) and makes infectious contacts with each neighbour at the points
of a Poisson process of rate `Λ(t)`, `t` the time since infection, of which only the first
transmits.

* `reproductionNumber_eq_meanOffspring`: `R₀ = κ E[1 - e^{-A}]` is the mean number of secondary
  infections of an early infective, with the degree-biased degree and `Bin(d - 1, 1 - e^{-a})`
  offspring given degree `d` and total infectivity `a`; `reproductionNumber_le_meanInfectivity`
  and `reproductionNumber_lt_meanInfectivity`: it is at most, and strictly less when `κ > 0` and
  the total infectivity is positive with positive probability, the homogeneous-mixing value
  `κ E[A]` of equal total infection pressure.
* `integral_firstContactRate` and `integral_infectionIntensity`: `∫ Λ₁ = 1 - e^{-A}` and
  `∫ β = R₀`.
* `exp_solves_renewal_iff`, `isGrowthRate_unique`, `isGrowthRate_sign`,
  `exists_isGrowthRate_of_one_le_reproductionNumber` and
  `isGrowthRate_iff_generationIntervalDensity`: the Lotka–Euler equation
  `∫₀^∞ β(t) e^{-r t} dt = 1` for the real-time growth rate `r` is the condition for
  `i(τ) = e^{r τ}` to solve the renewal equation of the expected incidence, has at most one
  solution, which has the sign of `R₀ - 1`, has one when `R₀ ≥ 1`, and is equivalent to
  `∫₀^∞ w₁(t) e^{-r t} dt = 1 / R₀`.
* `probFirstContactLE_div_probContact`: the law of the time `W₁` of the first contact across an
  edge, given at least one contact, in terms of the law of a single contact time.
* `probContacts_eq_geometric`, `probContacts_div_probContact` and
  `probFirstContactLE_div_probContact_of_exponential`,
  `contactTimeLaw_le_probFirstContactLE_div_probContact`: for a total infectivity `A`
  exponentially distributed with profile `A f`, `M` is geometric, and the generation interval
  is stochastically shorter than the contact interval.

Not stated here: that the expected incidence of the epidemic satisfies the renewal equation
`i(τ) = ∫ β(t) i(τ - t) dt` at all (the source's derivation from the branching structure of the
early epidemic), so that `r` is its real-time growth rate; the statements treat `β` and the
Lotka–Euler equation as defined above. The source's qualitative remarks (a network epidemic makes
its infections earlier in the infectious period, and approximating `w₁` by the contact-interval
density `w` misestimates `r`) are stated only through the inequalities above.

## References

* L. Pellis, S. E. F. Spencer, T. House, *Real-time growth rate for general stochastic SIR
  epidemics on unclustered networks*, Mathematical Biosciences 265 (2015), 65–81,
  <https://doi.org/10.1016/j.mbs.2015.04.006>; arXiv:1501.04824, Sections 2.1–2.5 (model,
  Eqs. (3)–(10)), 2.7 and 4 (Propositions 3 and 4). The locators below refer to the arXiv
  version.
* A. W. Marshall, I. Olkin, *A new method for adding a parameter to a family of distributions with
  application to the exponential and Weibull families*, Biometrika 84 (1997), 641–652, for the
  minimum of a geometric number of i.i.d. variables used in Proposition 4.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.ConfigurationNetworkGrowthRateWanted

open MeasureTheory ProbabilityTheory Real Set
open Domains.Biology.Epidemiology.ConfigurationNetworkGrowthRate

/-- **`R₀` is the mean number of secondary infections.** For a degree law `ν` with finite
variance and positive mean `E[D]` and a random infectivity profile `Λ` with finite mean total
infectivity, let the early infective have degree `d` with the degree-biased probability
`d ν{d} / E[D]` (the node reached along a uniformly chosen edge) and, given `d` and its total
infectivity `A = a`, infect each of its `d - 1` other neighbours (the remaining one infected it)
with probability `1 - e^{-a}`, so that the number of secondary infections is binomial with `d - 1`
trials (`binomialMass`). The expected number of secondary infections,
`∑_d (d ν{d} / E[D]) E[∑_{k < d} k · C(d - 1, k) (1 - e^{-A})^k (e^{-A})^{d - 1 - k}]`, equals
`R₀ = κ E[1 - e^{-A}]` with `κ = E[D(D - 1)] / E[D]` (`reproductionNumber`).

Source: Pellis–Spencer–House (2015), Section 2.3 (arXiv version), Eq. (3). -/
public theorem_wanted reproductionNumber_eq_meanOffspring {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure ℕ) (μ : Measure Ω) (Λ : Ω → ℝ → ℝ) (hν : IsDegreeLaw ν)
    (hΛ : IsInfectivityProfile μ Λ) :
    ∑' d : ℕ, (d : ℝ) * ν.real {d} / (∫ d : ℕ, (d : ℝ) ∂ν) *
        ∫ ω, ∑ k ∈ Finset.range d,
          (k : ℝ) * binomialMass (d - 1) (1 - exp (-totalInfectivity (Λ ω))) k ∂μ =
      reproductionNumber ν μ Λ

/-- **A network epidemic infects no more neighbours than homogeneous mixing of equal total
infection pressure.** For `ν` and `Λ` as in `reproductionNumber_eq_meanOffspring`, the
reproduction number `R₀ = κ E[1 - e^{-A}]` is at most the total infection pressure
`κ E[A]` of an infective, which is the value `R₀ʰ` of the homogeneously mixing model matched to it.

Source: Pellis–Spencer–House (2015), Sections 2.3 and 2.7 (arXiv version), Eq. (3) and the
matching condition `d* E[A] = R₀ʰ`, and the discussion of the Proposition below. -/
public theorem_wanted reproductionNumber_le_meanInfectivity {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure ℕ) (μ : Measure Ω) (Λ : Ω → ℝ → ℝ) (hν : IsDegreeLaw ν)
    (hΛ : IsInfectivityProfile μ Λ) :
    reproductionNumber ν μ Λ ≤ meanExcessDegree ν * ∫ ω, totalInfectivity (Λ ω) ∂μ

/-- **Strictly fewer neighbours are infected when the total infectivity is positive.** For `ν` and
`Λ` as in `reproductionNumber_eq_meanOffspring`, if the mean excess degree `κ` is positive and the
total infectivity is positive with positive probability, then `R₀ = κ E[1 - e^{-A}]` is strictly
less than `κ E[A]`.

Source: Pellis–Spencer–House (2015), Sections 2.3 and 2.7 (arXiv version). -/
public theorem_wanted reproductionNumber_lt_meanInfectivity {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure ℕ) (μ : Measure Ω) (Λ : Ω → ℝ → ℝ) (hν : IsDegreeLaw ν)
    (hΛ : IsInfectivityProfile μ Λ) (hκ : 0 < meanExcessDegree ν)
    (hpos : 0 < μ {ω | 0 < totalInfectivity (Λ ω)}) :
    reproductionNumber ν μ Λ < meanExcessDegree ν * ∫ ω, totalInfectivity (Λ ω) ∂μ

/-- **The first-contact rate integrates to the probability of a contact.** For a profile
`Λ` that is nonnegative on `t ≥ 0` and integrable on `(0, ∞)`, the first-contact rate
`Λ₁(t) = Λ(t) e^{-∫₀^t Λ}` is integrable on `(0, ∞)` and
`∫₀^∞ Λ₁ = 1 - e^{-A}`, with `A = ∫₀^∞ Λ`.

Source: Pellis–Spencer–House (2015), Section 2.4 (arXiv version), after Eq. (5). -/
public theorem_wanted integral_firstContactRate (Λ : ℝ → ℝ) (hnonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ Λ t)
    (hint : IntegrableOn Λ (Ioi 0)) :
    IntegrableOn (firstContactRate Λ) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), firstContactRate Λ t = 1 - exp (-totalInfectivity Λ)

/-- **The mean infection intensity integrates to `R₀`.** For `ν` and `Λ` as in
`reproductionNumber_eq_meanOffspring`, `β(t) = κ E[Λ₁(t)]` is integrable on `(0, ∞)` and
`∫₀^∞ β = R₀`.

Source: Pellis–Spencer–House (2015), Section 2.4 (arXiv version), Eq. (7) and the remark after
Eq. (9). -/
public theorem_wanted integral_infectionIntensity {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure ℕ) (μ : Measure Ω) (Λ : Ω → ℝ → ℝ) (hν : IsDegreeLaw ν)
    (hΛ : IsInfectivityProfile μ Λ) :
    IntegrableOn (infectionIntensity ν μ Λ) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), infectionIntensity ν μ Λ t = reproductionNumber ν μ Λ

/-- **The Lotka–Euler equation from the renewal equation.** For `ν` and `Λ` as in
`reproductionNumber_eq_meanOffspring`, the exponential `i(τ) = e^{r τ}` solves the renewal
equation `i(τ) = ∫₀^∞ β(t) i(τ - t) dt` of the expected incidence for every `τ` if and only if `r`
solves the Lotka–Euler equation `∫₀^∞ β(t) e^{-r t} dt = 1` (`IsGrowthRate`).

Source: Pellis–Spencer–House (2015), Section 2.4 (arXiv version), Eqs. (8)–(9). -/
public theorem_wanted exp_solves_renewal_iff {Ω : Type*} [MeasurableSpace Ω] (ν : Measure ℕ)
    (μ : Measure Ω) (Λ : Ω → ℝ → ℝ) (r : ℝ) :
    (∀ τ : ℝ, exp (r * τ) = ∫ t in Ioi (0 : ℝ), infectionIntensity ν μ Λ t * exp (r * (τ - t))) ↔
      IsGrowthRate ν μ Λ r

/-- **The real-time growth rate is unique.** For `ν` and `Λ` as in
`reproductionNumber_eq_meanOffspring`, at most one real number `r` solves the Lotka–Euler equation
`∫₀^∞ β(t) e^{-r t} dt = 1`.

Source: Pellis–Spencer–House (2015), Section 2.4 (arXiv version), after Eq. (9): "the solution
exists (provided `β` is not zero almost everywhere) and is unique". Existence is
`exists_isGrowthRate_of_one_le_reproductionNumber`. -/
public theorem_wanted isGrowthRate_unique {Ω : Type*} [MeasurableSpace Ω] (ν : Measure ℕ)
    (μ : Measure Ω) (Λ : Ω → ℝ → ℝ) (hν : IsDegreeLaw ν) (hΛ : IsInfectivityProfile μ Λ)
    {r₁ r₂ : ℝ} (h₁ : IsGrowthRate ν μ Λ r₁) (h₂ : IsGrowthRate ν μ Λ r₂) : r₁ = r₂

/-- **The growth rate has the sign of `R₀ - 1`.** For `ν` and `Λ` as in
`reproductionNumber_eq_meanOffspring`, a real solution `r` of the Lotka–Euler equation is strictly
negative, zero or strictly positive according as `R₀ < 1`, `R₀ = 1` or `R₀ > 1`.

Source: Pellis–Spencer–House (2015), Section 2.4 (arXiv version), Eq. (10) and the sentence after
it. -/
public theorem_wanted isGrowthRate_sign {Ω : Type*} [MeasurableSpace Ω] (ν : Measure ℕ)
    (μ : Measure Ω) (Λ : Ω → ℝ → ℝ) (hν : IsDegreeLaw ν) (hΛ : IsInfectivityProfile μ Λ)
    {r : ℝ} (h : IsGrowthRate ν μ Λ r) :
    (r < 0 ↔ reproductionNumber ν μ Λ < 1) ∧ (r = 0 ↔ reproductionNumber ν μ Λ = 1) ∧
      (0 < r ↔ 1 < reproductionNumber ν μ Λ)

/-- **A growth rate exists when `R₀ ≥ 1`.** For `ν` and `Λ` as in
`reproductionNumber_eq_meanOffspring`, if `R₀ ≥ 1` then the Lotka–Euler equation has a solution
`r ≥ 0`. For `R₀ < 1` a solution need not exist, since the integral `∫₀^∞ β(t) e^{-r t} dt` can
be infinite for every `r < 0`; the source asserts existence whenever `β` is not zero almost
everywhere, without this proviso, and this statement is its case `R₀ ≥ 1`.

Source: Pellis–Spencer–House (2015), Section 2.4 (arXiv version), after Eq. (9). -/
public theorem_wanted exists_isGrowthRate_of_one_le_reproductionNumber {Ω : Type*}
    [MeasurableSpace Ω] (ν : Measure ℕ) (μ : Measure Ω) (Λ : Ω → ℝ → ℝ) (hν : IsDegreeLaw ν)
    (hΛ : IsInfectivityProfile μ Λ) (h : 1 ≤ reproductionNumber ν μ Λ) :
    ∃ r : ℝ, 0 ≤ r ∧ IsGrowthRate ν μ Λ r

/-- **The Lotka–Euler equation in terms of the generation interval.** For `ν` and `Λ` as in
`reproductionNumber_eq_meanOffspring` with `R₀ > 0`, `r` solves the Lotka–Euler equation
`∫₀^∞ β(t) e^{-r t} dt = 1` if and only if
`∫₀^∞ w₁(t) e^{-r t} dt = 1 / R₀`, where `w₁(t) = E[Λ₁(t)] / E[1 - e^{-A}]` is the
generation-interval density (`generationIntervalDensity`); `β = R₀ w₁`.

Source: Pellis–Spencer–House (2015), Section 2.4 (arXiv version), Eq. (10). -/
public theorem_wanted isGrowthRate_iff_generationIntervalDensity {Ω : Type*}
    [MeasurableSpace Ω] (ν : Measure ℕ) (μ : Measure Ω) (Λ : Ω → ℝ → ℝ) (hν : IsDegreeLaw ν)
    (hΛ : IsInfectivityProfile μ Λ) (hR : 0 < reproductionNumber ν μ Λ) (r : ℝ) :
    IsGrowthRate ν μ Λ r ↔
      ∫ t in Ioi (0 : ℝ), generationIntervalDensity μ Λ t * exp (-r * t) =
        (reproductionNumber ν μ Λ)⁻¹

/-- **Generation versus contact intervals.** Given the profile `Λ`, the number `M` of infectious
contacts across an edge is Poisson with mean `A` and the contact times `T i` are i.i.d. with
density `Λ / A` (`contactLaw`), and `W₁` is the time of the first contact, the least `T i` with
`i < M`. For a random profile `Λ` as in `reproductionNumber_eq_meanOffspring` with total
infectivity positive with positive probability, for every `x`,
`P(W₁ ≤ x | M > 0) = 1 - E[e^{-A F_Λ(x)} - e^{-A}] / E[1 - e^{-A}]`, where
`F_Λ(x) = P(W ≤ x | M > 0, Λ)` is the distribution function of the law `contactTimeLaw` of a
single contact time given `Λ`. Here `P(M > 0, W₁ ≤ x)` and `P(M > 0)` are averages over the random
profile of the corresponding probabilities under `contactLaw` (`probFirstContactLE`,
`probContact`).

Source: Pellis–Spencer–House (2015), Section 4 (arXiv version), Proposition 3. -/
public theorem_wanted probFirstContactLE_div_probContact {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (Λ : Ω → ℝ → ℝ) (hΛ : IsInfectivityProfile μ Λ)
    (hpos : 0 < μ {ω | 0 < totalInfectivity (Λ ω)}) (x : ℝ) :
    probFirstContactLE μ Λ x / probContact μ Λ =
      1 - (∫ ω, (exp (-(totalInfectivity (Λ ω) * (contactTimeLaw (Λ ω)).real (Iic x))) -
          exp (-totalInfectivity (Λ ω))) ∂μ) /
        ∫ ω, (1 - exp (-totalInfectivity (Λ ω))) ∂μ

/-- **The number of contacts is geometric when the total infectivity is exponential.** Let the
infectivity profile be `A f` with `f` a probability density on `(0, ∞)` and the total infectivity
`A` exponentially distributed with rate `c > 0`, so `E[A] = 1 / c`, and put `p = 1 / (E[A] + 1)`.
Then the number `M` of infectious contacts across an edge has the geometric law
`P(M = m) = p (1 - p)^m`, `m = 0, 1, …` (`probContacts`).

Source: Pellis–Spencer–House (2015), Section 4.1 (arXiv version), Proposition 4 (1) in the
time-varying-infectivity case `Λ(t) = A f(t)` of its examples. The source states Proposition 4 for
every exponentially distributed `A`; its proof of part (3) takes the contact times to be i.i.d.
unconditionally, which holds for `Λ = A f` but not, for example, for the contact times of a
profile whose length is random. -/
public theorem_wanted probContacts_eq_geometric {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : Ω → ℝ) (hA : Measurable A) (c : ℝ) (hc : 0 < c)
    (hAexp : μ.map A = expMeasure c) (f : ℝ → ℝ) (hf : Measurable f)
    (hf₀ : ∀ t : ℝ, 0 ≤ t → 0 ≤ f t) (hf₁ : IntegrableOn f (Ioi 0))
    (hf₂ : ∫ t in Ioi (0 : ℝ), f t = 1) (m : ℕ) :
    probContacts μ (fun ω t => A ω * f t) m =
      (1 / (∫ ω, A ω ∂μ + 1)) * (1 - 1 / (∫ ω, A ω ∂μ + 1)) ^ m

/-- **Given a contact, the number of contacts is one plus a geometric variable.** Under the
hypotheses of `probContacts_eq_geometric`, with `p = 1 / (E[A] + 1)`, for every `m ≥ 1` the
probability `P(M = m | M > 0)` is `p (1 - p)^(m - 1)`, that is `M - 1` is geometric given `M > 0`.

Source: Pellis–Spencer–House (2015), Section 4.1 (arXiv version), Proposition 4 (2), in the
time-varying-infectivity case `Λ = A f` (see `probContacts_eq_geometric`). -/
public theorem_wanted probContacts_div_probContact {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : Ω → ℝ) (hA : Measurable A) (c : ℝ) (hc : 0 < c)
    (hAexp : μ.map A = expMeasure c) (f : ℝ → ℝ) (hf : Measurable f)
    (hf₀ : ∀ t : ℝ, 0 ≤ t → 0 ≤ f t) (hf₁ : IntegrableOn f (Ioi 0))
    (hf₂ : ∫ t in Ioi (0 : ℝ), f t = 1) (m : ℕ) (hm : 1 ≤ m) :
    probContacts μ (fun ω t => A ω * f t) m / probContact μ (fun ω t => A ω * f t) =
      (1 / (∫ ω, A ω ∂μ + 1)) * (1 - 1 / (∫ ω, A ω ∂μ + 1)) ^ (m - 1)

/-- **Distribution of the generation interval for exponential total infectivity.** Under the
hypotheses of `probContacts_eq_geometric`, with `p = 1 / (E[A] + 1)` and the contact time
`W ∼ f` with `G(x) = P(W > x)` (`contactTimeLaw f`), for every `x`,
`P(W₁ ≤ x | M > 0) = 1 - p G(x) / (1 - (1 - p) G(x))`.

Source: Pellis–Spencer–House (2015), Section 4.1 (arXiv version), Proposition 4 (3), Eq. (55), in
the time-varying-infectivity case `Λ = A f` (see `probContacts_eq_geometric`); Marshall–Olkin
(1997). -/
public theorem_wanted probFirstContactLE_div_probContact_of_exponential {Ω : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (A : Ω → ℝ) (hA : Measurable A)
    (c : ℝ) (hc : 0 < c) (hAexp : μ.map A = expMeasure c) (f : ℝ → ℝ) (hf : Measurable f)
    (hf₀ : ∀ t : ℝ, 0 ≤ t → 0 ≤ f t) (hf₁ : IntegrableOn f (Ioi 0))
    (hf₂ : ∫ t in Ioi (0 : ℝ), f t = 1) (x : ℝ) :
    probFirstContactLE μ (fun ω t => A ω * f t) x / probContact μ (fun ω t => A ω * f t) =
      1 - (1 / (∫ ω, A ω ∂μ + 1)) * (contactTimeLaw f).real (Ioi x) /
        (1 - (1 - 1 / (∫ ω, A ω ∂μ + 1)) * (contactTimeLaw f).real (Ioi x))

/-- **The generation interval is stochastically shorter than the contact interval.** Under the
hypotheses of `probContacts_eq_geometric`, for every `x` the probability that the first contact
across an edge is made by time `x`, given at least one contact, is at least the probability
`P(W ≤ x)` that a single contact time is at most `x`: `P(W ≤ x) ≤ P(W₁ ≤ x | M > 0)`.

Source: Pellis–Spencer–House (2015), Section 4.1 (arXiv version), after Proposition 4 and the
discussion in Section 4, in the time-varying-infectivity case `Λ = A f`. -/
public theorem_wanted contactTimeLaw_le_probFirstContactLE_div_probContact {Ω : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (A : Ω → ℝ) (hA : Measurable A)
    (c : ℝ) (hc : 0 < c) (hAexp : μ.map A = expMeasure c) (f : ℝ → ℝ) (hf : Measurable f)
    (hf₀ : ∀ t : ℝ, 0 ≤ t → 0 ≤ f t) (hf₁ : IntegrableOn f (Ioi 0))
    (hf₂ : ∫ t in Ioi (0 : ℝ), f t = 1) (x : ℝ) :
    (contactTimeLaw f).real (Iic x) ≤
      probFirstContactLE μ (fun ω t => A ω * f t) x / probContact μ (fun ω t => A ω * f t)

end WantedExt.Biology.Epidemiology.ConfigurationNetworkGrowthRateWanted
