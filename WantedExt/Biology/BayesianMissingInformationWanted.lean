/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.InformationTheory.FiniteEntropy
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.Probability.ConditionalProbability

/-!
# Bayesian estimation of controllable Markov kernels
-/

@[expose] public section

namespace WantedExt.Biology.BayesianMissingInformationWanted

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal BigOperators

/-- For finite sets of actions `A` and states `S`, a true kernel `Θ` and a model kernel `Φ`
whose rows `Θ_{as·}` and `Φ_{as·}` are probability vectors on `S`, the missing information in
bits is `I_M(Θ‖Φ) = ∑_a ∑_s D(Θ_{as·}‖Φ_{as·})`, where
`D(p‖q) = ∑_{s'} p(s') log₂(p(s') / q(s')) ∈ [0, ∞]`. A term with `p(s') = 0` counts `0`, and an
outcome with `p(s') > 0 = q(s')` makes the divergence `∞`.

Little and Sommer (2013, Eqs. 2–3, after Pfaffelhuber 1972) define `I_M` by this sum for kernels
with rows in the probability simplex and state no convention for zero model entries. -/
noncomputable def missingInformation {A S : Type*} [Fintype A] [Fintype S]
    (Θ Φ : A → S → PMF S) : ℝ≥0∞ :=
  ∑ a, ∑ s, (crossEntropy (Θ a s) (Φ a s) - ENNReal.ofReal (shannonEntropy (Θ a s)))

/-- For a measure `μ` on `Ω`, a random kernel `ω ↦ Θ(ω)` and a model `Φ`, the integral
`∫ I_M(Θ(ω)‖Φ) dμ(ω) ∈ [0, ∞]` (the lower integral when the integrand is not measurable). For a
probability law `μ` it is the expected missing information; Little and Sommer (2013, Theorem 1)
use it for the posterior law of `Θ` given the data, `E_{Θ|d}[I_M(Θ‖Φ)]`. -/
noncomputable def expectedMissingInformation {Ω A S : Type*} [MeasurableSpace Ω]
    [Fintype A] [Fintype S] (μ : Measure Ω) (Θ : Ω → A → S → PMF S)
    (Φ : A → S → PMF S) : ℝ≥0∞ :=
  ∫⁻ ω, missingInformation (Θ ω) Φ ∂μ

/-- For a measure `μ` on `Ω`, a random kernel `Θ`, an action `a` and a state `s`, the measure
`B ↦ ∫ Θ(ω)_{as·}(B) dμ(ω)` on `S` when `ω ↦ Θ(ω)_{as·}` is measurable, or more generally agrees
`μ`-almost everywhere with a measurable map; otherwise the zero measure if `μ = 0`, and, if
`μ ≠ 0`, a fixed measure on `S` that the definition leaves unspecified. For the posterior it is
the posterior predictive law of the next state, whose singleton values, for measurable rows and
singletons as in the theorem, are `p(s' | a, s, d) = E[Θ_{ass'} | d]`, which Little and Sommer
(2013, Section 2.3, Eq. 5) give as the Bayesian estimate. -/
noncomputable def predictiveNextState {Ω A S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] (μ : Measure Ω) (Θ : Ω → A → S → PMF S)
    (a : A) (s : S) : Measure S :=
  μ.bind (fun ω => (Θ ω a s).toMeasure)

/-- **The Bayesian estimate uniquely minimizes posterior expected missing information.**
For finite nonempty state and action spaces, let `Θ` be a random controllable Markov
kernel on a probability space with prior `prior`. Each row is a probability mass function.
Condition on the directly observed transition list being `d`. The observation event must
be measurable and have positive prior probability, the transition row laws must be
measurable, and every singleton of the state space is measurable; these conditions make the
conditional expectations and predictive mixtures well defined. No independence between rows
or finite-support prior is assumed.

The coordinatewise posterior mean is a valid kernel, uniquely minimizes the posterior
expectation of the unweighted sum of row divergences in bits, and its rows are the posterior
predictive next-state laws. In particular, its entries are the predictive singleton
probabilities. The minimum is finite, including when some mean entries are zero.

Source: D. Y. Little and F. T. Sommer, "Learning and exploration in action-perception loops",
Frontiers in Neural Circuits 7 (2013), 37, Sections 2.1–2.3, Eqs. 2–5, Theorem 1 and
Appendix A1, https://doi.org/10.3389/fncir.2013.00037. -/
public theorem_wanted posteriorMean_unique_minimizer {Ω A S : Type*}
    [MeasurableSpace Ω] [Fintype A] [Nonempty A] [Fintype S] [Nonempty S]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    (prior : Measure Ω) [IsProbabilityMeasure prior] (Θ : Ω → A → S → PMF S)
    (observed : Ω → List (A × S × S)) (d : List (A × S × S))
    (hdata : MeasurableSet {ω | observed ω = d})
    (hevidence : prior {ω | observed ω = d} ≠ 0)
    (hΘ : ∀ a s, Measurable (fun ω => (Θ ω a s).toMeasure)) :
    let posterior := prior[|{ω | observed ω = d}]
    IsProbabilityMeasure posterior ∧
    ∃ estimate : A → S → PMF S,
      (∀ a s s', (estimate a s s').toReal = ∫ ω, (Θ ω a s s').toReal ∂posterior) ∧
      expectedMissingInformation posterior Θ estimate < ∞ ∧
      (∀ Φ : A → S → PMF S,
        expectedMissingInformation posterior Θ estimate ≤
          expectedMissingInformation posterior Θ Φ ∧
        (expectedMissingInformation posterior Θ Φ =
          expectedMissingInformation posterior Θ estimate ↔ Φ = estimate)) ∧
      (∀ a s, predictiveNextState posterior Θ a s = (estimate a s).toMeasure)

end WantedExt.Biology.BayesianMissingInformationWanted
