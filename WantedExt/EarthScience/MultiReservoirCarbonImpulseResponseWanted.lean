/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

namespace WantedExt.EarthScience

open Set
open scoped BigOperators NNReal

/-- **Linear multi-reservoir carbon-cycle impulse response function.** Let `m ≥ 1`, let `a₀ ≥ 0`
be the unremoved fraction, and let `a i > 0` and `τ i > 0` be the fractions and adjustment times
of the decaying modes, with `a₀ + ∑ i, a i = 1` and `τ` strictly increasing. The unit-pulse
response `G` on nonnegative times is `a₀ + ∑ i, a i * exp (-t / τ i)` and lies in `[a₀, 1]`.
No value of `G` at negative times is prescribed.

On a nonnegative time horizon `T`, let `E` be a continuous emission-rate history on `[0, T]`.
Relative to the pre-industrial equilibrium `C₀`, an atmospheric path `C_A` has anomaly
`C_A(t) - C₀ = ∫₀ᵗ G(t - s) E(s) ds` on that interval if and only if the anomaly is the sum
of modes `c₀` and `c i` with zero initial values. The modes separately satisfy `c₀' = a₀ E`
and `(c i)' = a i * E - c i / τ i`, with derivatives taken within `[0, T]`. No constraint
is imposed on the paths outside the interval.

The page's assumptions `m ≥ 1`, `a₀ ≥ 0` and ordered adjustment times are retained. The
formulas and the relative bounds `[a₀, 1]` do not require a nonempty list, a nonnegative
constant term, or an ordering of the positive adjustment times.

Sources: F. Joos et al., “Carbon dioxide and climate impulse response functions for the
computation of greenhouse gas metrics: a multi-model analysis”, *Atmospheric Chemistry and
Physics* 13 (2013), 2793–2825, Eq. (11) and Table 5, https://doi.org/10.5194/acp-13-2793-2013,
for the multi-exponential kernel. M. R. Raupach, “The exponential eigenmodes of the
carbon–climate system, and their implications for ratios of responses to forcings”, *Earth
System Dynamics* 4 (2013), 31–49, Appendix A2, Eqs. (A13)–(A17),
https://doi.org/10.5194/esd-4-31-2013, for convolution and independent modes. The sources do
not prove the range bound and the closed-interval equivalence in the form stated here. -/
public def_wanted multi_reservoir_carbon_impulse_response (m : ℕ) (_hm : 1 ≤ m)
    (a₀ : ℝ) (_ha₀ : 0 ≤ a₀) (a τ : Fin m → ℝ)
    (ha : ∀ i, 0 < a i) (hτ : ∀ i, 0 < τ i) (_hτOrder : StrictMono τ)
    (hnorm : a₀ + ∑ i, a i = 1) :
    {G : ℝ → ℝ //
      (∀ t : ℝ, 0 ≤ t → G t = a₀ + ∑ i, a i * Real.exp (-t / τ i)) ∧
      (∀ t : ℝ, 0 ≤ t → G t ∈ Icc a₀ 1) ∧
      ∀ (T : ℝ≥0) (E : ℝ → ℝ),
        let time := Icc (0 : ℝ) (T : ℝ)
        ContinuousOn E time → ∀ (C₀ : ℝ) (C_A : ℝ → ℝ),
          (∀ t ∈ time, C_A t - C₀ = ∫ s in 0..t, G (t - s) * E s) ↔
            ∃ (c₀ : ℝ → ℝ) (c : Fin m → ℝ → ℝ),
              c₀ 0 = 0 ∧ (∀ i, c i 0 = 0) ∧
              (∀ t ∈ time, HasDerivWithinAt c₀ (a₀ * E t) time t) ∧
              (∀ i, ∀ t ∈ time, HasDerivWithinAt (c i) (a i * E t - c i t / τ i) time t) ∧
              ∀ t ∈ time, C_A t - C₀ = c₀ t + ∑ i, c i t}

end WantedExt.EarthScience
