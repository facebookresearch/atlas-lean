/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! # The Doppler-broadened line profile -/

open MeasureTheory ProbabilityTheory Set

namespace WantedExt.Physics

open Real

/-- Let atoms of mass `M > 0` in a gas at temperature `T > 0` have line-of-sight velocity component
`V`, a random variable on a probability space `(Ω, P)` with the centred normal law of variance
`k * T / M` (the one-dimensional Maxwell–Boltzmann law), where `k > 0` is Boltzmann's constant. An
atom with velocity component `v` interacts with light of frequency `ν = ν₀ * (1 + v / c)`
(first-order Doppler shift), where `ν₀ > 0` is the rest-frame transition frequency and `c > 0`
the speed of light. Then `ν` is normally distributed with mean `ν₀` and variance
`σ² = (ν₀ / c) ^ 2 * (k * T / M)`; the line profile is the Gaussian density of this law,
`gaussianPDFReal ν₀ σ²`, which is proportional to `exp (-(x - ν₀) ^ 2 / (2 * σ²))` in the
frequency `x`; and the set of frequencies at which the profile is at least half of its maximum is
the interval centred at `ν₀` whose full width at half maximum is
`Δν = 2 * √(2 * log 2) * σ = (ν₀ / c) * √(8 * k * T * log 2 / M)`.

The statement neglects natural, pressure and transit-time broadening and the second-order Doppler
shift, and does not give the numerical coefficient `7.16e-7` of the width for atomic mass in
unified atomic mass units (the numerical form of the width in Eq. (1) of the MIT guide below).

Sources: J. B. Tatum, [*Stellar Atmospheres*][tatum], §10.2 "Thermal Broadening" (the Gaussian law
of the line-of-sight velocity, the first-order shift, the Gaussian profile and its full width at
half maximum); MIT Department of Physics, *Doppler-Free Spectroscopy* (Junior Lab guide, 8.13–8.14),
Eq. (1) and the worked rubidium example, for the numerical form of the width.

[tatum]: https://phys.libretexts.org/Bookshelves/Astronomy__Cosmology/Stellar_Atmospheres_%28Tatum%29/10%3A_Line_Profiles/10.02%3A_Thermal_Broadening -/
public theorem_wanted doppler_broadened_line {k T M ν₀ c : ℝ} (hk : 0 < k) (hT : 0 < T)
    (hM : 0 < M) (hν₀ : 0 < ν₀) (hc : 0 < c) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (V : Ω → ℝ) (hV : HasLaw V (gaussianReal 0 (k * T / M).toNNReal) P) :
    let ν : Ω → ℝ := fun ω => ν₀ * (1 + V ω / c)
    let σ : ℝ := ν₀ / c * √(k * T / M)
    HasLaw ν (gaussianReal ν₀ (σ ^ 2).toNNReal) P ∧
    {x : ℝ | (1 / 2) * gaussianPDFReal ν₀ (σ ^ 2).toNNReal ν₀ ≤
        gaussianPDFReal ν₀ (σ ^ 2).toNNReal x} =
      Icc (ν₀ - ν₀ / c * √(8 * k * T * log 2 / M) / 2)
        (ν₀ + ν₀ / c * √(8 * k * T * log 2 / M) / 2) ∧
    ν₀ / c * √(8 * k * T * log 2 / M) = 2 * √(2 * log 2) * σ

end WantedExt.Physics
