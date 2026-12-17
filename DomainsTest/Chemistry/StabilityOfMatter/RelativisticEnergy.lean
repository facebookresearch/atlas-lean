/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Chemistry.StabilityOfMatter.RelativisticEnergy

/-!
# Checks of the relativistic kinetic energy definitions

Values of the two kinetic symbols at zero and at one, the bound of the massive symbol by the
massless one, the Fourier transform at the origin, and the vanishing of the kinetic and the
relativistic energy forms at the zero wavefunction.
-/

namespace Domains.Chemistry.StabilityOfMatter

open MeasureTheory

example (c : ℝ) : masslessSymbol c 0 = 0 := by
  simp [masslessSymbol]

example : masslessSymbol 1 1 = 2 * Real.pi := by
  simp [masslessSymbol]

example (c : ℝ) : massiveSymbol c 0 = 0 := by
  rw [massiveSymbol, show c ^ 4 = (c ^ 2) ^ 2 by ring]
  simp [Real.sqrt_sq (sq_nonneg c)]

/-- The massive symbol lies below the massless one. -/
example (c k : ℝ) (hc : 0 ≤ c) (hk : 0 ≤ k) : massiveSymbol c k ≤ masslessSymbol c k := by
  have ha : 0 ≤ c * (2 * Real.pi * k) := by positivity
  rw [massiveSymbol, masslessSymbol, sub_le_iff_le_add, Real.sqrt_le_iff]
  constructor
  · positivity
  · nlinarith [sq_nonneg c]

example (f : ParticlePositions 1 → ℂ) : fourierFn f 0 = ∫ x, f x := by
  simp [fourierFn]

example (ξ : ParticlePositions 1) : fourierFn (fun _ => 0) ξ = 0 := by
  simp [fourierFn]

example (t : ℝ → ℝ) : kineticFormFourier t (fun _ _ => 0 : SpinWaveFn 1 1) = 0 := by
  simp [kineticFormFourier, fourierFn]

example (t : ℝ → ℝ) (Z : Fin 1 → ℝ) (R : Fin 1 → Fin 3 → ℝ) :
    relativisticForm t Z R (fun _ _ => 0 : SpinWaveFn 1 1) = 0 := by
  simp [relativisticForm, kineticFormFourier, fourierFn, onConfig]

end Domains.Chemistry.StabilityOfMatter
