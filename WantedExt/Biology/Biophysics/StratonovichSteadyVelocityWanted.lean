/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Biophysics.OverdampedSmoluchowski
public import Mathlib.Basic.Real.Sign

/-! # Stratonovich steady velocity in a tilted periodic potential -/

namespace WantedExt.Biology.Biophysics.StratonovichSteadyVelocityWanted

open WantedExt.Biology.OverdampedSmoluchowskiWanted

/-- Let `L > 0` be the spatial period, `γ > 0` the friction, `kB > 0` the Boltzmann constant,
`T > 0` the temperature, `U` a `C²`, `L`-periodic potential, and `F` any real force.
Set `β = (kB * T)⁻¹`, `D = (β * γ)⁻¹` and `Ũ(x) = U(x) - F * x`.

There is exactly one stationary density: a nonnegative `C¹`, `L`-periodic function `P`
with integral one on `[0, L]` and spatially constant Smoluchowski probability current.
The same `P` is used at each time, so the current and velocity may be evaluated at time zero.
With `B = ∫₀ᴸ exp(-β * Ũ(x)) (∫ₓˣ⁺ᴸ exp(β * Ũ(y)) dy) dx`, its constant current and mean
velocity satisfy `J = D * (1 - exp(-β * F * L)) / B` and `v = L * J`.

The denominator `B` is positive, `v` has the sign of `F`, and `v = 0` exactly at zero force.
For any constant `U` and `F ≠ 0`, `B = L * (1 - exp(-β * F * L)) / (β * F)` and
`v = D * β * F = F / γ`. In the flat-potential gauge `U = 0`, the inner integral is
`exp(-β * F * x) * (1 - exp(-β * F * L)) / (β * F)` for every `x` when `F ≠ 0`.

Sources for the stationary state and current formula: H. Risken, *The Fokker–Planck Equation*,
2nd ed. (1989), Ch. 11, §11.2, https://doi.org/10.1007/978-3-642-61544-3; P. Reimann,
“Brownian motors: noisy transport far from equilibrium”, *Physics Reports* 361(2–4) (2002),
57–265, Sec. 2.5, Eqs. (2.36)–(2.38) and the following discussion of the sign,
https://doi.org/10.1016/S0370-1573(01)00081-3. The denominator positivity, zero-force
criterion and flat-potential evaluations are derived here from these formulas. -/
public theorem_wanted stratonovich_steady_velocity (L γ kB T F : ℝ) (hL : 0 < L) (hγ : 0 < γ)
    (hkB : 0 < kB) (hT : 0 < T) (U : ℝ → ℝ) (hU : ContDiff ℝ 2 U)
    (hperiod : Function.Periodic U L) :
    let β := (kB * T)⁻¹
    let D := (β * γ)⁻¹
    let inner (x : ℝ) := ∫ y in x..x + L, Real.exp (β * tiltedPotential U F y)
    let denom := ∫ x in 0..L, Real.exp (-β * tiltedPotential U F x) * inner x
    let current (P : ℝ → ℝ) (x : ℝ) := probabilityCurrent γ D F U (fun y _ ↦ P y) x 0
    let velocity (P : ℝ → ℝ) := meanDriftVelocity L γ F U (fun x _ ↦ P x) 0
    let IsStationary (P : ℝ → ℝ) := ContDiff ℝ 1 P ∧
      IsReducedDensity L (fun x _ ↦ P x) ∧ ∀ x, current P x = current P 0
    (∃! P, IsStationary P) ∧ 0 < denom ∧
      (∀ P, IsStationary P →
        current P 0 = D * (1 - Real.exp (-β * F * L)) / denom ∧
          velocity P = L * current P 0 ∧ Real.sign (velocity P) = Real.sign F ∧
          (velocity P = 0 ↔ F = 0)) ∧
      ((∀ x, U x = U 0) → F ≠ 0 →
        denom = L * (1 - Real.exp (-β * F * L)) / (β * F) ∧
          ∀ P, IsStationary P → velocity P = D * β * F ∧ velocity P = F / γ) ∧
      ((∀ x, U x = 0) → F ≠ 0 → ∀ x,
        inner x = Real.exp (-β * F * x) * (1 - Real.exp (-β * F * L)) / (β * F))

end WantedExt.Biology.Biophysics.StratonovichSteadyVelocityWanted
