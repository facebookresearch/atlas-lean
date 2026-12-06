/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Chemistry.Thermodynamics.BlackBodyEnergyFluctuations

/-!
# Checks for black-body fluctuations

Use unit `c, k, ν, T` and positive `h` to check the physical spectra, including the exact
crossover. A separate zero-temperature example checks only the total real extension.
-/

@[expose] public section

namespace Domains.Chemistry.Thermodynamics.BlackBodyEnergyFluctuations

-- Strict inequalities on each side of the Planck spectrum, with all parameters equal to one.
private theorem unit_spectral_order : wienDensity 1 1 1 1 1 < planckDensity 1 1 1 1 1 ∧
    planckDensity 1 1 1 1 1 < rayleighJeansDensity 1 1 1 1 :=
  density_bounds zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_lt_one

-- At h = log 2 and unit frequency and kT, the occupation is exactly one.
private theorem occupation_at_log_two : occupation (Real.log 2) 1 1 1 = 1 := by
  norm_num [occupation, Real.exp_log (show (0 : ℝ) < 2 by norm_num)]

-- The particle and wave terms coincide at the same crossover.
private theorem equal_terms_at_log_two : (Real.log 2 * 1 / (1 * 1) : ℝ) = Real.log 2 ∧
    waveTerm (Real.log 2) 1 1 1 1 = particleTerm (Real.log 2) 1 1 1 1 := by
  have hh : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc := (fluctuation_crossover hh zero_lt_one zero_lt_one zero_lt_one zero_lt_one).2.1
  have hp : 0 < particleTerm (Real.log 2) 1 1 1 1 := by
    simp only [particleTerm, planckDensity, one_pow, mul_one, div_one,
      Real.exp_log (show (0 : ℝ) < 2 by norm_num)]
    positivity
  exact ⟨by simp, (div_eq_one_iff_eq hp.ne').mp (hc.mpr (by simp))⟩

-- An independently simplified derivative at the crossover, not just the abstract identity.
private theorem derivative_at_log_two :
    HasDerivAt (planckDensity (Real.log 2) 1 1 1) (16 * Real.pi * (Real.log 2) ^ 2) 1 := by
  apply (hasDerivAt_planckDensity (Real.log_pos (by norm_num : (1 : ℝ) < 2))
    zero_lt_one zero_lt_one zero_lt_one zero_lt_one).congr_deriv
  norm_num [planckDensity, Real.exp_log, Real.pi_ne_zero]
  field_simp [Real.pi_ne_zero]
  ring

-- A zero-width band has neither mean energy nor variance.
private theorem zero_width_band :
    bandMean 1 1 1 1 1 1 1 = 0 ∧ bandVariance 1 1 1 1 1 1 1 = 0 := by
  simp [bandMean, bandVariance]

-- On [1, 2] at unit parameters, the temperature derivative of the mean equals the variance.
private theorem unit_band_fluctuation :
    deriv (bandMean 1 1 1 1 1 2) 1 = bandVariance 1 1 1 1 1 2 1 := by
  simpa only [one_pow, one_mul] using
    (band_fluctuation (a := 1) (b := 2) zero_lt_one zero_lt_one zero_lt_one zero_lt_one
      zero_lt_one (by norm_num) zero_lt_one)

-- The continuum integral of the mode density 8πf² on [1, 2] exceeds its left-endpoint rectangle.
private theorem strict_mode_rectangle : modeDensity 1 1 < ∫ f in (1 : ℝ)..2, modeDensity 1 f := by
  simpa only [one_mul, show (2 : ℝ) - 1 = 1 by norm_num, mul_one] using
    (band_mode_count (c := 1) (V := 1) (a := 1) (b := 2)
      zero_lt_one zero_lt_one zero_lt_one (by norm_num)).2

-- T = 0 is outside the hypotheses; total division does not preserve the strict physical order.
private theorem nonphysical_zero_temperature :
    planckDensity 1 1 1 1 0 = 0 ∧ 0 < wienDensity 1 1 1 1 0 := by
  simp [planckDensity, wienDensity, Real.pi_pos]

end Domains.Chemistry.Thermodynamics.BlackBodyEnergyFluctuations
