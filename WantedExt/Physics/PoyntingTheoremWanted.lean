/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import PhyslibExt.Circuits.BoxTerminalFlux
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.CrossProduct

open MeasureTheory Set
open PhyslibExt.Circuits.BoxTerminalFlux

namespace WantedExt.Physics

/-- For a field `F : (Fin 3 → ℝ) → (Fin 3 → ℝ)` and a point `x`, let `D` be its Fréchet derivative
at `x` and `eₖ` the kth coordinate unit vector. Component `i` of the curl is
`(D eᵢ₊₁)ᵢ₊₂ − (D eᵢ₊₂)ᵢ₊₁`, with indices modulo 3. If `F` is not Fréchet differentiable at `x`,
the curl is the zero vector. -/
public noncomputable def coordinateCurl (F : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => fderiv ℝ F x (Pi.single (i + 1) 1) (i + 2) -
    fderiv ℝ F x (Pi.single (i + 2) 1) (i + 1)

/-- Let `Ω ⊆ ℝ³` and `J ⊆ ℝ` be open, with `c > 0` and `ε₀ > 0`. On `Ω × J`, suppose
`E` and `B` are jointly continuously differentiable, `j` is continuous, and
`curl E = −∂ₜB` and `c² curl B = j/ε₀ + ∂ₜE`. Then the fields have energy density
`u = (ε₀ / 2) E · E + (ε₀ c² / 2) B · B` and flux `S = ε₀ c² (E × B)` satisfying
`∂ₜu + div S = -E · j`. On every closed box contained in the spatial domain, the time derivative
of the enclosed energy is minus the sum of the six outward face fluxes minus the integral of
`E · j`. The fields are represented by ambient functions with regularity required only on
`Ω × J`. The divergence equations are not used.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II,
New Millennium Edition, Basic Books, 2010, Sections 27-2–27-4, Eqs. (27.6)–(27.15). -/
public theorem_wanted poynting_theorem (Ω : Set (Fin 3 → ℝ)) (J : Set ℝ)
    (hΩ : IsOpen Ω) (hJ : IsOpen J) (c ε₀ : ℝ) (hc : 0 < c) (hε₀ : 0 < ε₀)
    (E B j : (Fin 3 → ℝ) → ℝ → Fin 3 → ℝ)
    (hE : ContDiffOn ℝ 1 (Function.uncurry E) (Ω ×ˢ J))
    (hB : ContDiffOn ℝ 1 (Function.uncurry B) (Ω ×ˢ J))
    (hj : ContinuousOn (Function.uncurry j) (Ω ×ˢ J))
    (hFaraday : ∀ x ∈ Ω, ∀ t ∈ J,
      coordinateCurl (fun y => E y t) x = -deriv (B x) t)
    (hAmpere : ∀ x ∈ Ω, ∀ t ∈ J,
      c ^ 2 • coordinateCurl (fun y => B y t) x = (ε₀⁻¹) • j x t + deriv (E x) t) :
    let u : (Fin 3 → ℝ) → ℝ → ℝ := fun x t =>
      ε₀ / 2 * dotProduct (E x t) (E x t) +
        ε₀ * c ^ 2 / 2 * dotProduct (B x t) (B x t)
    let S : (Fin 3 → ℝ) → ℝ → Fin 3 → ℝ := fun x t =>
      (ε₀ * c ^ 2) • crossProduct (E x t) (B x t)
    (∀ x ∈ Ω, ∀ t ∈ J,
      deriv (u x) t + fderivDivergence (fderiv ℝ (fun y => S y t)) x =
        -dotProduct (E x t) (j x t)) ∧
    (∀ (a b : Fin 3 → ℝ), a ≤ b → Icc a b ⊆ Ω → ∀ t ∈ J,
      HasDerivAt (fun s => ∫ x in Icc a b, u x s)
        (-(∑ f : Fin 6, boxOutwardFlux a b (fun x => S x t) f) -
          ∫ x in Icc a b, dotProduct (E x t) (j x t)) t)

end WantedExt.Physics
