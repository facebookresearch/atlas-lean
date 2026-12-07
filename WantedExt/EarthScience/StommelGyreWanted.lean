/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import PhyslibExt.EarthScience.Sverdrup
public import PhyslibExt.EarthScience.EkmanPumping
public import PhyslibExt.EarthScience.EkmanSpiral
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open Set
open scoped ContDiff

namespace EarthScience

/-- Stommel's barotropic gyre boundary-value problem on a rectangular beta-plane basin:
`Lx, Ly, H, ρ₀, β > 0`, smooth horizontal surface stress `τ`, and positive Rayleigh drag `r`.
Coordinates are eastward `x`, northward `y`, and upward `z`; `H` is the constant ocean depth.
The missing data is a solution predicate, with its defining equation and refinements, rather
than a streamfunction solution. A solution is `C²` on the closed basin, satisfies
`r * Δψ + β * ∂ₓψ = (∂ₓτʸ - ∂ᵧτˣ) / ρ₀` in its interior, and is zero on all four walls.
Transport `(-∂ᵧψ, ∂ₓψ, 0)` then has zero normal component on each wall.

The predicate also includes zero drag. For a fixed streamfunction the operator tends to
`β * ∂ₓψ` as `r → 0⁺`; this states an operator limit, without requiring convergence of
solutions. A zero-drag solution satisfies interior Sverdrup balance and transport, and its
zonal stress-curl integral must vanish at every latitude if both east and west walls are zero.
Derivatives at the basin boundary are taken within the coordinate intervals.

The interior transport uses the convention of `sverdrup_transport`; the stress curl is the
forcing in `ekman_pumping_divergence`, and Rayleigh drag parameterizes bottom Ekman-layer
dissipation, whose local balance is described by `ekman_spiral_ode`.

Sources: H. Stommel, *The westward intensification of wind-driven ocean currents*,
Trans. AGU 29(2) (1948), 202–206, DOI:10.1029/TR029i002p00202;
G. K. Vallis, *Atmospheric and Oceanic Fluid Dynamics*, 2nd ed. (2017), Section 19.1,
DOI:10.1017/9781107588417; J. Pedlosky, *Geophysical Fluid Dynamics*, 2nd ed. (1987),
Section 5.5, DOI:10.1007/978-1-4612-4650-3. -/
public def_wanted stommelGyreEquation (Lx Ly H ρ₀ β : ℝ)
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hH : 0 < H) (hρ : 0 < ρ₀) (hβ : 0 < β)
    (τ : ℝ × ℝ → Fin 3 → ℝ)
    (hτ : ContDiffOn ℝ ∞ τ (Icc 0 Lx ×ˢ Icc 0 Ly))
    (hτz : ∀ p ∈ Icc 0 Lx ×ˢ Icc 0 Ly, τ p 2 = 0) :
    let basin := Icc 0 Lx ×ˢ Icc 0 Ly
    let interior := Ioo 0 Lx ×ˢ Ioo 0 Ly
    let dx : (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ := fun φ p =>
      derivWithin (fun x => φ (x, p.2)) (Icc 0 Lx) p.1
    let dy : (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ := fun φ p =>
      derivWithin (fun y => φ (p.1, y)) (Icc 0 Ly) p.2
    let lap : (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ := fun ψ p => dx (dx ψ) p + dy (dy ψ) p
    let curl : ℝ × ℝ → ℝ := fun p => dx (fun q => τ q 1) p - dy (fun q => τ q 0) p
    let transport : (ℝ × ℝ → ℝ) → ℝ × ℝ → Fin 3 → ℝ := fun ψ p =>
      ![-dy ψ p, dx ψ p, 0]
    { Sol : ℝ → (ℝ × ℝ → ℝ) → Prop //
      (∀ r ψ, Sol r ψ ↔
        0 ≤ r ∧ ContDiffOn ℝ 2 ψ basin ∧
        (∀ p ∈ interior, r * lap ψ p + β * dx ψ p = curl p / ρ₀) ∧
        (∀ y ∈ Icc 0 Ly, ψ (0, y) = 0 ∧ ψ (Lx, y) = 0) ∧
        (∀ x ∈ Icc 0 Lx, ψ (x, 0) = 0 ∧ ψ (x, Ly) = 0)) ∧
      (∀ r, 0 < r → ∀ ψ, Sol r ψ →
        (∀ y ∈ Icc 0 Ly, transport ψ (0, y) 0 = 0 ∧ transport ψ (Lx, y) 0 = 0) ∧
        (∀ x ∈ Icc 0 Lx, transport ψ (x, 0) 1 = 0 ∧ transport ψ (x, Ly) 1 = 0)) ∧
      (∀ ψ p, p ∈ interior →
        Filter.Tendsto (fun r : ℝ => r * lap ψ p + β * dx ψ p)
          (nhdsWithin 0 (Ioi 0)) (nhds (β * dx ψ p))) ∧
      (∀ ψ, Sol 0 ψ → ∀ p ∈ interior,
        β * transport ψ p 1 = curl p / ρ₀ ∧ transport ψ p 1 = curl p / (ρ₀ * β)) ∧
      (∀ ψ, ContDiffOn ℝ 2 ψ basin →
        (∀ p ∈ interior, β * dx ψ p = curl p / ρ₀) →
        (∀ y ∈ Icc 0 Ly, ψ (0, y) = 0 ∧ ψ (Lx, y) = 0) →
        ∀ y ∈ Icc 0 Ly, ∫ x in (0 : ℝ)..Lx, curl (x, y) = 0) }

end EarthScience
