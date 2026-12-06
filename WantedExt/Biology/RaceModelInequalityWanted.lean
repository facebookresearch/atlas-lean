/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.CDF
public import Mathlib.Probability.HasLaw
public import Mathlib.Order.Monotone.Monovary

/-!
# Race model inequality from the Fréchet–Hoeffding bounds

In a redundant-signals reaction-time experiment, the distribution functions of
reaction time to a visual stimulus alone, an auditory stimulus alone, and both
together satisfy the race model inequality under the race-model assumption.
-/

@[expose] public section

namespace WantedExt.Biology.RaceModelInequalityWanted

open MeasureTheory ProbabilityTheory

/-- **Race model inequality.** In a redundant-signals reaction-time experiment,
let `V` and `A` be the unimodal reaction times with distribution functions `F_V`
and `F_A`, and let `(Vhat, Ahat)` be a coupling of `V` and `A` on one
probability space (so `Vhat` has the law of `V` and `Ahat` has the law of `A`).
Under the race model, the bimodal distribution function `F_VA` is triggered by
whichever channel finishes first:
`F_VA t = P(Vhat ≤ t or Ahat ≤ t) = F_V t + F_A t - Hhat(t, t)`, where `Hhat`
is the joint distribution function of the coupling. Then for all `t ≥ 0`,
`max (F_V t) (F_A t) ≤ F_VA t ≤ min (F_V t + F_A t) 1`.
The bounds are sharp: if `Vhat` and `Ahat` are comonotone (`Monovary Vhat Ahat`:
their increments always agree in sign, maximal positive dependence) then
`F_VA t = max (F_V t) (F_A t)`, and if they are countermonotone
(`Antivary Vhat Ahat`: their increments always disagree in sign, maximal negative
dependence) then
`F_VA t = min (F_V t + F_A t) 1`; via Sklar's theorem these are the diagonal
of the Fréchet–Hoeffding bounds `max (u + v - 1) 0 ≤ C(u, v) ≤ min u v`
on the copula of the coupling.

Source: the inequality is due to J. O. Miller, "Divided attention: Evidence for coactivation with
redundant signals", Cognitive Psychology 14 (1982), 247–279,
https://doi.org/10.1016/0010-0285(82)90010-X. The coupling and copula presentation and the clauses
on attaining the bounds follow H. Colonius, "An invitation to coupling and copulas: With
applications to multisensory modeling", Journal of Mathematical Psychology 74 (2016), 2–10,
https://doi.org/10.1016/j.jmp.2016.02.004. Preprint version: arXiv:1511.05303 (2015), Section 3.1
(Theorems 12 and 14), Section 3.5 (Example 16) and Section 4 (Example 20),
https://doi.org/10.48550/arXiv.1511.05303. -/
public theorem_wanted race_model_inequality
    {ΩV ΩA Ω : Type*} [MeasurableSpace ΩV] [MeasurableSpace ΩA] [MeasurableSpace Ω]
    {μV : Measure ΩV} [IsProbabilityMeasure μV]
    {μA : Measure ΩA} [IsProbabilityMeasure μA]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {V : ΩV → ℝ} {A : ΩA → ℝ} {Vhat Ahat : Ω → ℝ}
    (hV : Measurable V) (hA : Measurable A)
    (hVhat : Measurable Vhat) (hAhat : Measurable Ahat)
    (hcplV : HasLaw Vhat (μV.map V) μ)
    (hcplA : HasLaw Ahat (μA.map A) μ)
    (F_VA : ℝ → ℝ)
    (hrace : ∀ t : ℝ, F_VA t = μ.real {ω | Vhat ω ≤ t ∨ Ahat ω ≤ t}) :
    ∀ t : ℝ, 0 ≤ t →
      (max (cdf (μV.map V) t) (cdf (μA.map A) t) ≤ F_VA t ∧
        F_VA t ≤ min (cdf (μV.map V) t + cdf (μA.map A) t) 1) ∧
      (Monovary Vhat Ahat → F_VA t = max (cdf (μV.map V) t) (cdf (μA.map A) t)) ∧
      (Antivary Vhat Ahat → F_VA t = min (cdf (μV.map V) t + cdf (μA.map A) t) 1)

end WantedExt.Biology.RaceModelInequalityWanted
