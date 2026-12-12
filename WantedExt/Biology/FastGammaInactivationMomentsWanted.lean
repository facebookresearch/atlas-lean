/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Moments.Variance

/-!
# Conditional passage-time moments under fast gamma inactivation
-/

@[expose] public section

namespace WantedExt.Biology.FastGammaInactivationMomentsWanted

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Asymptotics

/-- Independent passage time with law `μ` and gamma inactivation with shape `β` and rate `λ`. -/
noncomputable def jointLaw (μ : Measure ℝ≥0∞) (β r : ℝ) : Measure (ℝ≥0∞ × ℝ) :=
  μ.prod (gammaMeasure β r)

/-- The passage time is strictly less than the inactivation time; infinite passages fail. -/
def beatEvent : Set (ℝ≥0∞ × ℝ) :=
  {z | z.1 < ENNReal.ofReal z.2}

/-- The joint law conditioned on successful passage. -/
noncomputable def condLaw (μ : Measure ℝ≥0∞) (β r : ℝ) : Measure (ℝ≥0∞ × ℝ) :=
  (jointLaw μ β r)[|beatEvent]

/-- The real-order conditional passage-time moment, using the finite value on success. -/
noncomputable def condMoment (μ : Measure ℝ≥0∞) (β r m : ℝ) : ℝ :=
  ∫ z, Real.rpow z.1.toReal m ∂condLaw μ β r

/-- The variance of the finite passage-time value under the conditional law. -/
noncomputable def condVariance (μ : Measure ℝ≥0∞) (β r : ℝ) : ℝ :=
  variance (fun z => z.1.toReal) (condLaw μ β r)

/-- **Conditional moments under fast gamma inactivation.** Let `μ` be a passage-time
probability law satisfying `t log P(τ ≤ t) → -C` as `t → 0+`, where `C > 0`. For independent
inactivation of any fixed real shape `β > 0` and rate `λ > 0`, the success-conditioned law is
normalized and its moments of every real order `m ≥ 1` are integrable. These moments satisfy
`E[τ^m | τ < σ] ∼ (C / λ)^(m / 2)` as `λ → ∞`. Moreover, `λ Var[τ | τ < σ] → 0` and the
conditional coefficient of variation tends to zero.

Passage times take values in `ℝ≥0∞`, permitting failure to arrive. On `beatEvent` they are
finite, so `ENNReal.toReal` gives their actual value. No finite unconditional moment is
assumed. The short-time condition forces positive passage times almost surely. The leading
order is independent of the fixed shape: `β = 1` gives exponential inactivation, and positive
integer shapes give sums of independent exponential clocks with the same rate. This is an
asymptotic statement, without an assertion of equality at finite rates.

Sources: Sean D. Lawley, "The Effects of Fast Inactivation on Conditional First Passage Times
of Mortal Diffusive Searchers", SIAM Journal on Applied Mathematics 81 (2021), 1–24,
https://doi.org/10.1137/20m1324818; arXiv:2003.05515 (2020), Sections 2–3 (main theorem,
shape independence remark, and conditional variance and coefficient of variation corollary),
https://doi.org/10.48550/arXiv.2003.05515. -/
public theorem_wanted condMoments_gamma_inactivation
    (μ : Measure ℝ≥0∞) [IsProbabilityMeasure μ] (C β : ℝ) (hC : 0 < C) (hβ : 0 < β)
    (hshort : Tendsto (fun t : ℝ => t * Real.log (μ (Iic (ENNReal.ofReal t))).toReal)
      (nhdsWithin 0 (Ioi 0)) (nhds (-C))) :
    (∀ r : ℝ, 0 < r → IsProbabilityMeasure (condLaw μ β r) ∧
      ∀ m : ℝ, 1 ≤ m → Integrable (fun z : ℝ≥0∞ × ℝ => Real.rpow z.1.toReal m)
        (condLaw μ β r)) ∧
    (∀ m : ℝ, 1 ≤ m →
      (fun r : ℝ => condMoment μ β r m) ~[atTop]
        (fun r : ℝ => Real.rpow (C / r) (m / 2))) ∧
    Tendsto (fun r : ℝ => r * condVariance μ β r) atTop (nhds 0) ∧
    Tendsto (fun r : ℝ => Real.sqrt (condVariance μ β r) / condMoment μ β r 1)
      atTop (nhds 0)

end WantedExt.Biology.FastGammaInactivationMomentsWanted
