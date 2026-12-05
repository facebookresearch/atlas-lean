/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# The Doppler-broadened line profile

## i. Overview

Under a centred Gaussian velocity law, a first-order Doppler shift gives a Gaussian frequency law.
Its half-maximum superlevel set is a closed interval whose width is computed below.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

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
public theorem doppler_broadened_line {k T M ν₀ c : ℝ} (hk : 0 < k) (hT : 0 < T)
    (hM : 0 < M) (hν₀ : 0 < ν₀) (hc : 0 < c) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (V : Ω → ℝ) (hV : HasLaw V (gaussianReal 0 (k * T / M).toNNReal) P) :
    let ν : Ω → ℝ := fun ω => ν₀ * (1 + V ω / c)
    let σ : ℝ := ν₀ / c * √(k * T / M)
    HasLaw ν (gaussianReal ν₀ (σ ^ 2).toNNReal) P ∧
    {x : ℝ | (1 / 2) * gaussianPDFReal ν₀ (σ ^ 2).toNNReal ν₀ ≤
        gaussianPDFReal ν₀ (σ ^ 2).toNNReal x} =
      Icc (ν₀ - ν₀ / c * √(8 * k * T * log 2 / M) / 2)
        (ν₀ + ν₀ / c * √(8 * k * T * log 2 / M) / 2) ∧
    ν₀ / c * √(8 * k * T * log 2 / M) = 2 * √(2 * log 2) * σ := by
  intro ν σ
  have hthermal : 0 < k * T / M := by positivity
  have hσ : 0 < σ := by dsimp [σ]; positivity
  have hlog : 0 < log 2 := log_pos (by norm_num)
  have hwidth : ν₀ / c * √(8 * k * T * log 2 / M) = 2 * √(2 * log 2) * σ := by
    have hfactor : 8 * k * T * log 2 / M = 4 * ((2 * log 2) * (k * T / M)) := by ring
    rw [hfactor, sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), sqrt_mul (by positivity : 0 ≤ 2 * log 2),
      show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]]
    dsimp [σ]
    ring
  refine ⟨?_, ?_, hwidth⟩
  · let varianceScale : ℝ≥0 := ⟨(ν₀ / c) ^ 2, sq_nonneg _⟩
    have hvariance : varianceScale * (k * T / M).toNNReal = (σ ^ 2).toNNReal := by
      apply NNReal.eq
      rw [NNReal.coe_mul, Real.coe_toNNReal _ hthermal.le, Real.coe_toNNReal _ (sq_nonneg σ)]
      change (ν₀ / c) ^ 2 * (k * T / M) = (ν₀ / c * √(k * T / M)) ^ 2
      rw [mul_pow, sq_sqrt hthermal.le]
    have hshift := gaussianReal_const_add (gaussianReal_const_mul hV (ν₀ / c)) ν₀
    rw [mul_zero, zero_add] at hshift
    rw [← hvariance]
    apply hshift.congr
    filter_upwards with ω
    dsimp [ν]
    ring
  · rw [hwidth, show 2 * √(2 * log 2) * σ / 2 = √(2 * log 2) * σ by ring]
    ext x
    simp only [mem_ofPred_eq, mem_Icc, gaussianPDFReal_def, Real.coe_toNNReal _ (sq_nonneg σ),
      sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), neg_zero, zero_div, exp_zero, mul_one]
    have hprefactor : 0 < (√(2 * π * σ ^ 2))⁻¹ := by positivity
    have hhalf : exp (-log 2) = (1 / 2 : ℝ) := by
      rw [exp_neg, exp_log (by norm_num : (0 : ℝ) < 2), one_div]
    rw [mul_comm (1 / 2 : ℝ), mul_le_mul_iff_right₀ hprefactor, ← hhalf, exp_le_exp,
      le_div_iff₀ (by positivity : 0 < 2 * σ ^ 2)]
    have hradius : 0 ≤ √(2 * log 2) * σ := by positivity
    have hradius_sq : (√(2 * log 2) * σ) ^ 2 = 2 * log 2 * σ ^ 2 := by
      rw [mul_pow, sq_sqrt (by positivity)]
    calc
      _ ↔ (x - ν₀) ^ 2 ≤ (√(2 * log 2) * σ) ^ 2 := by
        rw [hradius_sq]
        constructor <;> intro h <;> linarith only [h]
      _ ↔ _ := by
        rw [sq_le_sq, abs_of_nonneg hradius, abs_le]
        constructor <;> rintro ⟨hl, hu⟩ <;> constructor <;> linarith only [hl, hu]

end WantedExt.Physics
