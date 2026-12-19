/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Topology.Order.LocalExtr
public import WantedExt.Physics.AsymptoticStructure.Common

/-! # Schneider's minimum magnification theorem -/

open Set MeasureTheory Matrix
open scoped ContDiff

namespace WantedExt.Physics.GravitationalLensing

/-- **Schneider's minimum magnification theorem.** In the thin-lens setting of Burke's theorem
(smooth, bounded, integrable convergence `κ ≥ 0`; smooth lens potential `ψ` with `∇²ψ = 2κ` and
bounded deflection `α = ∇ψ` given by `glDeflection`), with Fermat potential
`T_β(θ) = |θ - β|²/2 - ψ(θ)` (`glFermatPotential`), Jacobian
`A = !![1 - κ - γ₁, -γ₂; -γ₂, 1 - κ + γ₁]` (`glLensJacobian`), shear modulus
`|γ| = √(γ₁² + γ₂²)` (`glShearNorm`) and magnification `μ = 1/det A = 1/((1 - κ)² - |γ|²)`
(`glMagnification`):

* for every source position `β`, `T_β` attains a global minimum, and every global minimum is an
  image (`η(θ₀) = β`);
* every image `θ₀` that is a local minimum of `T_β` with `det A(θ₀) ≠ 0` satisfies
  `0 ≤ κ(θ₀) < 1` and `μ(θ₀) ≥ 1/(1 - κ(θ₀))² ≥ 1`, with `μ(θ₀) = 1` only if `κ(θ₀) = 0` and
  `γ(θ₀) = 0`;
* every source not on a caustic has an image with `μ ≥ 1`.

Sources: P. Schneider, "The amplification caused by gravitational bending of light", Astron.
Astrophys. 140 (1984), 119; P. Schneider, J. Ehlers, E. E. Falco, *Gravitational Lenses*
(Springer, 1992). -/
public theorem_wanted schneider_minimumMagnification (κ ψ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hκsmooth : ContDiff ℝ ∞ κ) (hκnonneg : ∀ θ, 0 ≤ κ θ)
    (hκbdd : ∃ K : ℝ, ∀ θ, κ θ ≤ K) (hκint : Integrable κ)
    (hψ : ContDiff ℝ ∞ ψ) (hpoisson : ∀ θ, glConvergence ψ θ = κ θ)
    (hdefl : ∀ θ, gradient ψ θ = glDeflection κ θ)
    (hbdd : ∃ B : ℝ, ∀ θ, ‖gradient ψ θ‖ ≤ B) :
    (∀ β : EuclideanSpace ℝ (Fin 2),
      (∃ θ₀, IsMinOn (glFermatPotential ψ β) univ θ₀) ∧
      ∀ θ₀, IsMinOn (glFermatPotential ψ β) univ θ₀ → θ₀ ∈ glImages ψ β) ∧
    (∀ (β θ₀ : EuclideanSpace ℝ (Fin 2)), θ₀ ∈ glImages ψ β →
      IsLocalMin (glFermatPotential ψ β) θ₀ → (glLensJacobian ψ θ₀).det ≠ 0 →
        0 ≤ κ θ₀ ∧ κ θ₀ < 1 ∧
        1 / (1 - κ θ₀) ^ 2 ≤ glMagnification ψ θ₀ ∧ 1 ≤ 1 / (1 - κ θ₀) ^ 2 ∧
        (glMagnification ψ θ₀ = 1 → κ θ₀ = 0 ∧ glShearNorm ψ θ₀ = 0)) ∧
    ∀ β : EuclideanSpace ℝ (Fin 2), (∀ θ ∈ glImages ψ β, (glLensJacobian ψ θ).det ≠ 0) →
      ∃ θ ∈ glImages ψ β, 1 ≤ glMagnification ψ θ

end WantedExt.Physics.GravitationalLensing
