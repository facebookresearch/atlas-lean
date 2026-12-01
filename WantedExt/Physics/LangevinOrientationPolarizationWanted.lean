/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # Orientation polarization of polar molecules -/

open Asymptotics Filter Topology Set MeasureTheory

namespace WantedExt.Physics

open Real

/-- Let `N > 0` molecules per unit volume each carry a dipole of magnitude `p₀ > 0` with energy
`U = -p₀ * E * cos θ` in a uniform field `E ≥ 0`, where `θ` is the angle to the field, at
temperature `T > 0` with Boltzmann's constant `k > 0`, and let their directions be distributed on
the sphere with density proportional to the Boltzmann factor `exp (-U / (k * T))`. With
`x = p₀ * E / (k * T)`, the average `⟨cos θ⟩` is the ratio of
`∫ θ in 0..π, cos θ * exp (x * cos θ) * sin θ` to `∫ θ in 0..π, exp (x * cos θ) * sin θ`, and the
polarization along the field is `P = N * p₀ * ⟨cos θ⟩`. Let the Langevin function be
`L x = coth x - 1 / x = cosh x / sinh x - 1 / x` for `x ≠ 0` and `L 0 = 0`. Then:

1. `⟨cos θ⟩ = L x` for every `x ≥ 0`, so `P = N * p₀ * L x`;
2. `L` is odd and real-analytic on `ℝ`, `0 ≤ L x < 1` for `x ≥ 0`, `L x → 1` as `x → ∞`, and
   `L x = x / 3 + O (x ^ 3)` as `x → 0`;
3. `P = N * p₀ ^ 2 / (3 * k * T) * E + O (E ^ 3)` as `E → 0`, and `P / (ε₀ * E) → N * p₀ ^ 2 /
   (3 * ε₀ * k * T)` as `E → 0⁺`, which is the first-order value of `κ - 1 = P / (ε₀ * E)` for a
   dilute gas, where the local field is the applied field and `ε₀ > 0`.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II,
New Millennium Edition, Section 11-3, for the model, Eqs. (11.14)–(11.16) and (11.19), and for the
weak-field results, Eqs. (11.20) and (11.21), which the source obtains after linearizing the
Boltzmann factor, Eq. (11.17). The closed form `L`, its properties and the cubic remainder are the
exact evaluation of the same average, by direct integration, and are not in that section; the
function is named after P. Langevin, *Sur la théorie du magnétisme*, J. Phys. Théor. Appl. 4 (1905),
678–693, which was cited for attribution and not consulted. -/
public theorem_wanted langevin_orientation_polarization {N p₀ k T ε₀ : ℝ} (hN : 0 < N)
    (hp : 0 < p₀) (hk : 0 < k) (hT : 0 < T) (hε : 0 < ε₀) :
    let L : ℝ → ℝ := fun x => if x = 0 then 0 else cosh x / sinh x - 1 / x
    let avg : ℝ → ℝ := fun E =>
      (∫ θ in (0 : ℝ)..π, cos θ * exp (p₀ * E / (k * T) * cos θ) * sin θ) /
        ∫ θ in (0 : ℝ)..π, exp (p₀ * E / (k * T) * cos θ) * sin θ
    let P : ℝ → ℝ := fun E => N * p₀ * avg E
    (∀ E : ℝ, 0 ≤ E → avg E = L (p₀ * E / (k * T)) ∧ P E = N * p₀ * L (p₀ * E / (k * T))) ∧
    (AnalyticOn ℝ L univ ∧ (∀ x : ℝ, L (-x) = -L x) ∧ (∀ x : ℝ, 0 ≤ x → 0 ≤ L x ∧ L x < 1) ∧
      Tendsto L atTop (𝓝 1) ∧ ((fun x : ℝ => L x - x / 3) =O[𝓝 0] fun x : ℝ => x ^ 3)) ∧
    (((fun E : ℝ => P E - N * p₀ ^ 2 / (3 * k * T) * E) =O[𝓝 0] fun E : ℝ => E ^ 3) ∧
      Tendsto (fun E : ℝ => P E / (ε₀ * E)) (𝓝[>] 0) (𝓝 (N * p₀ ^ 2 / (3 * ε₀ * k * T))))

end WantedExt.Physics
