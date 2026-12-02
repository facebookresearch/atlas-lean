/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Chemistry.Thermodynamics.QuantumOscillatorHighTemp

/-!
# Unit-parameter checks for the oscillator energies

The energies are total real expressions. All four parameters are one in the physical checks;
the final check at zero frequency tests only the all-real extension, not the physical model.
-/

@[expose] public section

namespace Domains.Chemistry.Thermodynamics.QuantumOscillatorHighTemp

private theorem unit_bracketing :
    planckOscillatorEnergy 1 1 1 1 < 1 ∧ 1 < zeroPointOscillatorEnergy 1 1 1 1 := by
  simpa using oscillatorEnergy_bracketing (h := 1) (ν := 1) (k := 1) (T := 1)
    zero_lt_one zero_lt_one zero_lt_one zero_lt_one

private theorem unit_coth : zeroPointOscillatorEnergy 1 1 1 1 =
    1 / 2 * (Real.cosh (1 / 2) / Real.sinh (1 / 2)) := by
  simpa using zeroPointOscillatorEnergy_eq_coth (h := 1) (ν := 1) (k := 1) (T := 1)
    zero_lt_one zero_lt_one zero_lt_one zero_lt_one

private theorem unit_heat_capacity :
    DifferentiableAt ℝ (planckOscillatorEnergy 1 1 1) 1 ∧
    DifferentiableAt ℝ (zeroPointOscillatorEnergy 1 1 1) 1 ∧
    deriv (zeroPointOscillatorEnergy 1 1 1) 1 = deriv (planckOscillatorEnergy 1 1 1) 1 :=
  deriv_zeroPointOscillatorEnergy zero_lt_one zero_lt_one zero_lt_one zero_lt_one

private theorem zero_frequency_extension :
    planckOscillatorEnergy 1 0 1 1 = 0 ∧ zeroPointOscillatorEnergy 1 0 1 1 = 0 := by
  simp [planckOscillatorEnergy, zeroPointOscillatorEnergy]

end Domains.Chemistry.Thermodynamics.QuantumOscillatorHighTemp
