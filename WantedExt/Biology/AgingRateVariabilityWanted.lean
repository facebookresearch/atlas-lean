/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Demography.AgingRateEigenproblem

/-! # Analytic targets for physiological aging with independent newborn speeds

The finite-terminal-age acceleration claim is not included: extension of an
increasing density by zero introduces a downward jump, and the boundary term in
the curvature integration by parts need not have the required sign.

Source: Olivier, <https://arxiv.org/abs/1602.06970v2>, Theorems 3–5 and Lemma 7.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology

namespace WantedExt.Biology.AgingRateVariabilityWanted

open Domains.Biology.Demography.AgingRateVariability

/-- The division-age law has mass one and no mass at birth, even when the
physiological hazard diverges at a finite terminal age.

Source: Olivier, <https://arxiv.org/abs/1602.06970v2>, Eqs. (6), (9), and proof of Theorem 4. -/
theorem_wanted division_law_probability (h : Hazard) :
    IsProbabilityMeasure (divisionLaw h) ∧ ∀ᵐ a ∂(divisionLaw h), a ∈ ageDomain h.last ∧ 0 < a

/-- For a probability law of strictly positive newborn speeds, the positive
Euler–Lotka root exists and is unique. Strict decrease includes the origin,
where the two-daughter characteristic equals two. The exponential limit at
infinity follows from positive division times rather than a uniform lower
bound on them.

Derived here with the probability law formulation, including Dirac speeds.

Source: Olivier, <https://arxiv.org/abs/1602.06970v2>, proof of Theorem 4 and Lemma 7. -/
theorem_wanted characteristic_root (h : Hazard) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ v ∂ν, 0 < v) :
    ContinuousOn (characteristic h ν) (Ici 0) ∧
    StrictAntiOn (characteristic h ν) (Ici 0) ∧ characteristic h ν 0 = 2 ∧
    Tendsto (characteristic h ν) atTop (𝓝 0) ∧ ∃! growth, IsMalthus h ν growth

/-- The eigenproblem has normalized profiles at the positive characteristic
root. The direct profile is positive on the positive-density speeds, not on
all declared speeds. Uniqueness is on the active phase domain, not for
arbitrary extensions of both profiles outside it.

Derived here with the adjoint formula evaluated after cancelling the common
speed-density factor, so it is not totalized to zero when that density vanishes.

Source: Olivier, <https://arxiv.org/abs/1602.06970v2>, Theorem 3 and Lemma 7. -/
theorem_wanted normalized_eigenproblem (h : Hazard) (r : SpeedDensity) :
    ∃ growth c d, 0 < c ∧ 0 < d ∧ IsMalthus h (speedLaw r) growth ∧
      IsEigenpair h r growth (directProfile h r growth c) (adjointProfile h growth d) ∧
      (∀ a ∈ ageDomain h.last, ∀ v ∈ r.domain,
        (0 < directProfile h r growth c a v ↔ 0 < r.density v) ∧
        0 < adjointProfile h growth d a v) ∧
      ∀ k N φ, IsEigenpair h r k N φ → k = growth ∧
        ∀ a ∈ ageDomain h.last, ∀ v ∈ r.domain,
          N a v = directProfile h r growth c a v ∧ φ a v = adjointProfile h growth d a v

/-- A strictly decreasing division-age density in the sense of `B' < B²`
slows growth under the source's genuinely distributed newborn rate. A
continuous probability density cannot concentrate on one speed. At a finite
terminal age the downward boundary term has the same sign as the interior
curvature contribution.

Source: Olivier, <https://arxiv.org/abs/1602.06970v2>, Theorem 4(i). -/
theorem_wanted variability_slows (h : Hazard) (r : SpeedDensity)
    (hB : ∀ a ∈ ageDomain h.last, ∃ d < (h.rate a) ^ 2,
      HasDerivWithinAt h.rate d (ageDomain h.last) a)
    {variableRate referenceRate : ℝ} (hv : IsMalthus h (speedLaw r) variableRate)
    (hr : IsMalthus h (Measure.dirac (meanSpeed (speedLaw r))) referenceRate) :
    variableRate < referenceRate

/-- A single positive branch gives the characteristic roots for all spreads
from zero through one. On an open neighborhood it is twice continuously
differentiable; the derivative at zero vanishes and the scaled Taylor
remainder tends to zero from positive spreads. The denominator of the
corrected second derivative is strictly positive.

Derived here by implicit differentiation with bounded positive speeds. Near
zero spread the age-polynomial derivatives are dominated by exponential
age damping, not by an unassumed raw moment of the age distribution.

Source: Olivier, <https://arxiv.org/abs/1602.06970v2>, Theorem 5, Propositions 8–9. -/
theorem_wanted small_spread (h : Hazard) (r : SpeedDensity) :
    ∃ (J : Set ℝ) (growth : ℝ → ℝ), IsOpen J ∧ Icc 0 1 ⊆ J ∧
      (∀ α ∈ J, IsMalthus h (spreadLaw (speedLaw r) α) (growth α)) ∧
      ContDiffOn ℝ 2 growth J ∧ deriv growth 0 = 0 ∧
      0 < referenceMoment h (growth 0) (meanSpeed (speedLaw r)) ∧
      deriv (deriv growth) 0 = spreadCurvature h (speedLaw r) (growth 0) ∧
      Tendsto (fun α => (growth α - growth 0 - α ^ 2 / 2 *
        spreadCurvature h (speedLaw r) (growth 0)) / α ^ 2) (𝓝[>] 0) (𝓝 0)

end WantedExt.Biology.AgingRateVariabilityWanted
