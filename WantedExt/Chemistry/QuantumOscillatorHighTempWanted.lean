/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Chemistry.Thermodynamics.QuantumOscillatorHighTemp

/-! # High-temperature limit of an oscillator with zero-point energy -/

@[expose] public section

open Filter Asymptotics Topology
open Domains.Chemistry.Thermodynamics.QuantumOscillatorHighTemp

namespace WantedExt.Chemistry

/-- For fixed positive Planck constant `h`, frequency `ν`, and Boltzmann constant `k`,
the zero-point oscillator energy has the hyperbolic-cotangent representation; the Planck
and zero-point oscillator energies strictly bracket `k * T` at every positive temperature;
both energies have correction `(h * ν) ^ 2 / (12 * k * T)` with remainder `O(T⁻³)` as
`T → +∞`; their differences from `k * T` tend respectively to `-(h * ν / 2)` and `0`;
and both are differentiable at positive temperatures with equal temperature derivatives
at fixed frequency, so the zero-point energy is invisible in the heat capacity. The reused
definitions use total real division; the physical claims concern positive temperatures.

Formula sources: the oscillator partition function and mean energy with zero-point energy
are P. Ellgen, Thermodynamics and Chemical Equilibrium, LibreTexts, §22.6 (per-mode
energies; divide the crystal energy by `3 * N`); the `1 / 12` coefficient comes from the
Bernoulli generating function, NIST DLMF §24.2 equation 24.2.1 and Table 24.2.1.
Historical context: A. Einstein and O. Stern, Annalen der Physik 345 (1913), 551–560,
doi:10.1002/andp.19133450309; P. W. Milonni and M.-L. Shih, American Journal of Physics 59
(1991), 684–698, doi:10.1119/1.16772. The combined conclusion as stated is established by
`zeroPointOscillatorEnergy_eq_coth`, `oscillatorEnergy_bracketing`,
`planckOscillatorEnergy_expansion`, `zeroPointOscillatorEnergy_expansion`,
`tendsto_zeroPointOscillatorEnergy_sub_classical`,
`tendsto_planckOscillatorEnergy_sub_classical`, and `deriv_zeroPointOscillatorEnergy` in
`Domains.Chemistry.Thermodynamics.QuantumOscillatorHighTemp`. -/
public theorem_wanted zeroPointOscillatorEnergy_high_temperature
    (h ν k : ℝ) (hh : 0 < h) (hν : 0 < ν) (hk : 0 < k) :
    (∀ T : ℝ, 0 < T →
      zeroPointOscillatorEnergy h ν k T = h * ν / 2 *
        (Real.cosh (h * ν / (k * T) / 2) / Real.sinh (h * ν / (k * T) / 2))) ∧
    (∀ T : ℝ, 0 < T →
      planckOscillatorEnergy h ν k T < k * T ∧
        k * T < zeroPointOscillatorEnergy h ν k T) ∧
    ((fun T => planckOscillatorEnergy h ν k T -
        (k * T - h * ν / 2 + (h * ν) ^ 2 / (12 * k * T)))
      =O[atTop] (fun T : ℝ => (T ^ 3)⁻¹)) ∧
    ((fun T => zeroPointOscillatorEnergy h ν k T -
        (k * T + (h * ν) ^ 2 / (12 * k * T)))
      =O[atTop] (fun T : ℝ => (T ^ 3)⁻¹)) ∧
    Tendsto (fun T => zeroPointOscillatorEnergy h ν k T - k * T) atTop (𝓝 0) ∧
    Tendsto (fun T => planckOscillatorEnergy h ν k T - k * T)
      atTop (𝓝 (-(h * ν / 2))) ∧
    (∀ T : ℝ, 0 < T →
      DifferentiableAt ℝ (planckOscillatorEnergy h ν k) T ∧
      DifferentiableAt ℝ (zeroPointOscillatorEnergy h ν k) T ∧
      deriv (zeroPointOscillatorEnergy h ν k) T =
        deriv (planckOscillatorEnergy h ν k) T)

end WantedExt.Chemistry
