/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.InformationTheory.FiniteEntropy
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.Probability.ConditionalProbability

/-! # Missing information of controllable Markov kernels -/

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

end WantedExt.Biology.BayesianMissingInformationWanted
