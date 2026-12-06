/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Chemistry.Kinetics.ArrheniusConductance

/-!
# Exact checks for Arrhenius conductance

With prefactor `5`, scale `2`, and energy `6`, the reciprocal-temperature slope is `-3`.
Temperatures `2` and `4` give normalized log readings `-3/2` and `-3/4` and recover the energy
`6`. Positive, zero and negative energies give opposite strict orders or equal readings on this
window. The zero-temperature control is about total division only, not the physical model.
-/

@[expose] public section

namespace Domains.Chemistry.Kinetics.ArrheniusConductance

-- Check the normalized readings against the defining formula, independently of the fit lemmas.
private theorem normalized_readings : Real.log (arrheniusConductance 5 6 2 2 / 5) = -(3 / 2 : ℝ) ∧
    Real.log (arrheniusConductance 5 6 2 4 / 5) = -(3 / 4 : ℝ) := by
  constructor <;> norm_num [arrheniusConductance, mul_div_cancel_left₀, Real.log_exp]

-- These raw readings, not values defined by the model, give an exact slope and energy.
private theorem secant_and_energy :
    let G₁ := 5 * Real.exp (-(3 / 2 : ℝ))
    let G₂ := 5 * Real.exp (-(3 / 4 : ℝ))
    (Real.log G₂ - Real.log G₁) / (1 / 4 - 1 / 2) = -3 ∧
      -2 * (Real.log G₂ - Real.log G₁) / (1 / 4 - 1 / 2) = 6 := by
  dsimp
  rw [Real.log_mul (by norm_num) (Real.exp_ne_zero _), Real.log_exp,
    Real.log_mul (by norm_num) (Real.exp_ne_zero _), Real.log_exp]
  constructor <;> ring

-- The public recovery formula also works when the observations are supplied in reverse order.
private theorem recover_reversed : -2 * (Real.log (arrheniusConductance 5 6 2 2) -
    Real.log (arrheniusConductance 5 6 2 4)) / (1 / 2 - 1 / 4) = 6 := by
  apply recover_activationEnergy <;> norm_num

-- Increasing, flat, and decreasing on the same two positive temperatures.
private theorem increasing_witness :
    arrheniusConductance 5 6 2 2 < arrheniusConductance 5 6 2 4 := by
  apply arrheniusConductance_strictMonoOn <;> norm_num [Set.mem_Ioi]

private theorem constant_witness :
    arrheniusConductance 5 0 2 2 = 5 ∧ arrheniusConductance 5 0 2 4 = 5 := by
  simp

private theorem decreasing_witness :
    arrheniusConductance 5 (-6) 2 4 < arrheniusConductance 5 (-6) 2 2 := by
  apply arrheniusConductance_strictAntiOn <;> norm_num [Set.mem_Ioi]

-- A negative reading cannot be fitted, even though the total real logarithm is sign-insensitive.
private theorem negative_reading : Real.log (-(5 * Real.exp (-(3 / 2 : ℝ))) / 5) = -(3 / 2 : ℝ) ∧
    -(5 * Real.exp (-(3 / 2 : ℝ))) ≠ arrheniusConductance 5 6 2 2 := by
  constructor
  · rw [neg_div, Real.log_neg_eq_log, mul_div_cancel_left₀ _ (by norm_num), Real.log_exp]
  · exact ne_of_lt ((neg_lt_zero.mpr (mul_pos (by norm_num) (Real.exp_pos _))).trans
      (arrheniusConductance_pos (by norm_num) _ _ _))

-- At zero temperature the extension returns the prefactor even for nonzero activation energy.
private theorem zero_temperature :
    arrheniusConductance 5 6 2 0 = 5 := by simp [arrheniusConductance]

-- Distinct energies give a genuine two-channel obstruction on [2, 4].
private theorem two_channels (C E : ℝ) : ¬ Set.EqOn
    (fun T ↦ arrheniusConductance 5 6 2 T + arrheniusConductance 3 1 2 T)
    (arrheniusConductance C E 2) (Set.Icc 2 4) := by
  apply sum_ne_single_on_window <;> norm_num

-- A fit equal to zero outside [2, 4] still has the fitted slope at the reciprocal endpoint 1/4.
private theorem slope_at_window_endpoint :
    let G (T : ℝ) := if T ∈ Set.Icc 2 4 then arrheniusConductance 5 6 2 T else 0
    G 5 = 0 ∧ HasDerivWithinAt (fun u ↦ Real.log (G (1 / u))) (-3)
      (Set.Icc (1 / 4) (1 / 2)) (1 / 4) := by
  intro G
  constructor
  · norm_num [G, Set.mem_Icc]
  · have hfit : Set.EqOn G (arrheniusConductance 5 6 2) (Set.Icc 2 4) := by
      intro T hT
      simp only [G, ite_eq_left hT]
    have h := hasDerivWithinAt_log_inv_of_eqOn (by norm_num : (0 : ℝ) < 5) (by norm_num)
      (by norm_num) hfit (x := 1 / 4) (by norm_num [Set.mem_Icc])
    norm_num at h ⊢
    exact h

-- An energy of 6 at scale 2 gives activation temperature 3 in the reactor rate formula.
private theorem rate_coordinates (T : ℝ) : arrheniusConductance 5 6 2 T =
    Chemistry.ReactingTransportPorts.arrheniusRateConstant 5 3 T := by
  simpa only [show (6 / 2 : ℝ) = 3 by norm_num] using
    arrheniusConductance_eq_arrheniusRateConstant 5 6 2 T

end Domains.Chemistry.Kinetics.ArrheniusConductance
