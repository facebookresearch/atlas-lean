/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Sedov–Taylor self-similar blast wave -/

namespace WantedExt.Physics.AstrophysicalFluids

open Real

@[expose] public section

/-- The spherically symmetric compressible Euler equations of an ideal gas with adiabatic index
`γ`, for density `ρ r t`, radial velocity `u r t` and pressure `p r t`, at every `(r, t) ∈ S`:
`∂ₜρ + ∂ᵣ(ρu) + 2ρu/r = 0`, `∂ₜu + u ∂ᵣu + ∂ᵣp / ρ = 0` and
`∂ₜ(p ρ^(-γ)) + u ∂ᵣ(p ρ^(-γ)) = 0` (adiabatic entropy transport). -/
def fluidSphericalEulerOn (γ : ℝ) (ρ u p : ℝ → ℝ → ℝ) (S : Set (ℝ × ℝ)) : Prop :=
  ∀ z ∈ S,
    deriv (fun s => ρ z.1 s) z.2 + deriv (fun r => ρ r z.2 * u r z.2) z.1 +
        2 * ρ z.1 z.2 * u z.1 z.2 / z.1 = 0 ∧
    deriv (fun s => u z.1 s) z.2 + u z.1 z.2 * deriv (fun r => u r z.2) z.1 +
        deriv (fun r => p r z.2) z.1 / ρ z.1 z.2 = 0 ∧
    deriv (fun s => p z.1 s * ρ z.1 s ^ (-γ)) z.2 +
        u z.1 z.2 * deriv (fun r => p r z.2 * ρ r z.2 ^ (-γ)) z.1 = 0

end

/-- **Sedov–Taylor self-similar blast wave.** Let `1 < γ < 7` (for `γ > 7` a central vacuum
cavity forms), ambient density `ρ₀ > 0` and energy `E > 0`. There are `ξ₀ > 0` and continuous
profiles `U, Ω, Π` on `[0, 1]`, `C¹` on `(0, 1]`, such that with shock radius
`R(t) = ξ₀ (E t² / ρ₀) ^ (1/5)`, `Ṙ = 2R/(5t)`, and `u = Ṙ U(r/R)`, `ρ = ρ₀ Ω(r/R)`,
`p = ρ₀ Ṙ² Π(r/R)`:

* the spherical Euler equations (`fluidSphericalEulerOn`) hold for `t > 0`, `0 < r < R(t)`;
* the strong-shock values are `U(1) = 2/(γ+1)`, `Ω(1) = (γ+1)/(γ-1)`, `Π(1) = 2/(γ+1)`;
* Sedov's energy integral `(½ΩU² + γΠ/(γ-1)) U = (½ΩU² + Π/(γ-1)) ξ` holds on `(0, 1]`
  (zero energy flux through each comoving similarity sphere);
* the energy is `E = ∫₀^{R(t)} (½ρu² + p/(γ-1)) 4πr² dr` for every `t > 0`;
* `ξ₀` is unique: any `ξ₀'` with profiles satisfying all of the above equals `ξ₀`;
* for `γ = 7/5`, `1.032 < ξ₀ < 1.034`.

Sources: L. I. Sedov, "Propagation of strong shock waves", Prikladnaya Matematika i Mekhanika 10
(1946), 241–250; G. I. Taylor, "The formation of a blast wave by a very intense explosion. I.
Theoretical discussion", Proceedings of the Royal Society of London A 201 (1950), 159–174,
doi:10.1098/rspa.1950.0049; Ya. B. Zel'dovich and Yu. P. Raizer, *Physics of Shock Waves and
High-Temperature Hydrodynamic Phenomena*, Dover (2002), ISBN 978-0-486-42002-8. -/
public theorem_wanted sedov_taylor_blast_wave (γ ρ₀ E : ℝ) (hγ : 1 < γ) (hγ7 : γ < 7)
    (hρ₀ : 0 < ρ₀) (hE : 0 < E) :
    let Good : ℝ → (ℝ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ) → Prop := fun ξ₀ U Ω Pf =>
      let R : ℝ → ℝ := fun t => ξ₀ * (E * t ^ 2 / ρ₀) ^ (1 / 5 : ℝ)
      let Rd : ℝ → ℝ := fun t => 2 * R t / (5 * t)
      let u : ℝ → ℝ → ℝ := fun r t => Rd t * U (r / R t)
      let ρ : ℝ → ℝ → ℝ := fun r t => ρ₀ * Ω (r / R t)
      let p : ℝ → ℝ → ℝ := fun r t => ρ₀ * Rd t ^ 2 * Pf (r / R t)
      0 < ξ₀ ∧
      ContinuousOn U (Set.Icc 0 1) ∧ ContinuousOn Ω (Set.Icc 0 1) ∧
      ContinuousOn Pf (Set.Icc 0 1) ∧
      ContDiffOn ℝ 1 U (Set.Ioc 0 1) ∧ ContDiffOn ℝ 1 Ω (Set.Ioc 0 1) ∧
      ContDiffOn ℝ 1 Pf (Set.Ioc 0 1) ∧
      (∀ ξ ∈ Set.Ioc (0 : ℝ) 1, 0 < Ω ξ ∧ 0 < Pf ξ) ∧
      fluidSphericalEulerOn γ ρ u p {z : ℝ × ℝ | 0 < z.2 ∧ 0 < z.1 ∧ z.1 < R z.2} ∧
      U 1 = 2 / (γ + 1) ∧ Ω 1 = (γ + 1) / (γ - 1) ∧ Pf 1 = 2 / (γ + 1) ∧
      (∀ ξ ∈ Set.Ioc (0 : ℝ) 1,
        (Ω ξ * U ξ ^ 2 / 2 + γ * Pf ξ / (γ - 1)) * U ξ =
          (Ω ξ * U ξ ^ 2 / 2 + Pf ξ / (γ - 1)) * ξ) ∧
      ∀ t : ℝ, 0 < t →
        E = ∫ r in (0 : ℝ)..R t,
          (ρ r t * u r t ^ 2 / 2 + p r t / (γ - 1)) * (4 * π * r ^ 2)
    ∃ ξ₀ : ℝ, (∃ U Ω Pf : ℝ → ℝ, Good ξ₀ U Ω Pf) ∧
      (∀ ξ₀' : ℝ, (∃ U Ω Pf : ℝ → ℝ, Good ξ₀' U Ω Pf) → ξ₀' = ξ₀) ∧
      (γ = 7 / 5 → 1.032 < ξ₀ ∧ ξ₀ < 1.034)

end WantedExt.Physics.AstrophysicalFluids
