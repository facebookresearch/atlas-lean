/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.LinearAlgebra.Trace
public import PhyslibExt.Chemistry.QuantityCalculus

namespace WantedExt.Physics.NavierStokesNondimensionalizationWanted

public abbrev Space := EuclideanSpace ℝ (Fin 3)

public noncomputable def acceleration (u : ℝ × Space → Space) (t : ℝ) (x : Space) : Space :=
  deriv (fun s => u (s, x)) t + fderiv ℝ (fun y => u (t, y)) x (u (t, x))

public noncomputable def divergence (u : ℝ × Space → Space) (t : ℝ) (x : Space) : ℝ :=
  LinearMap.trace ℝ Space (fderiv ℝ (fun y => u (t, y)) x).toLinearMap

public noncomputable def dimensionlessIBVP (R : ℝ) (Ω : Set Space)
    (a : Space → Space) (b : ℝ × Space → Space)
    (u : ℝ × Space → Space) (p : ℝ × Space → ℝ) : Prop :=
  ContDiffOn ℝ 2 u (Set.univ ×ˢ Ω) ∧ ContDiffOn ℝ 2 p (Set.univ ×ˢ Ω) ∧
    (∀ t x, x ∈ Ω →
      acceleration u t x = -gradient (fun y => p (t, y)) x +
        R⁻¹ • Laplacian.laplacian (fun y => u (t, y)) x ∧ divergence u t x = 0) ∧
    (∀ x ∈ Ω, u (0, x) = a x) ∧
    (∀ t x, x ∈ frontier Ω → u (t, x) = b (t, x))

/-- Nondimensionalization of constant-density incompressible Navier–Stokes with a conservative
body force. Let `L, U, ρ, ν > 0`, `μ = ρν`, and let `Ω ⊆ ℝ³` be open. Time ranges over `ℝ`.
The velocity `u`, pressure `p`, and potential `Φ` are jointly `C²` on `ℝ × Ω`; the potential
may depend on time. Spatial gradient and Laplacian are Euclidean, divergence is the trace of
the spatial derivative, and acceleration is `∂ₜu + Dₓu(u)`. Suppose
`ρ acceleration(u) = -∇(p + ρΦ) + μ Δu` and `div u = 0` throughout `ℝ × Ω`.

Set `Re = UL/ν`, `Ω* = {x* | Lx* ∈ Ω}`, and `F(t*,x*) = ((L/U)t*, Lx*)`.
Then `μ > 0`, `Re = ρUL/μ > 0`, and `Ω*` is open. The actual transformed fields
`u* = U⁻¹ • u ∘ F`, `p* = (p + ρΦ) ∘ F / (ρU²)`, and
`pᵥ* = (p + ρΦ) ∘ F / (μU/L)` are jointly `C²` on `ℝ × Ω*` and satisfy
`acceleration(u*) = -∇*p* + Re⁻¹ Δ*u*`, `div* u* = 0`,
`pᵥ* = Re p*`, and `Re acceleration(u*) = -∇*pᵥ* + Δ*u*`.
For any initial velocity `a` on `Ω` and Dirichlet velocity `b` on `ℝ × ∂Ω` satisfied by `u`,
the transformed fields solve the dimensionless initial-boundary-value problem with
`a*(x*) = U⁻¹ • a(Lx*)` and `b* = U⁻¹ • b ∘ F`. Such a problem means joint `C²` regularity,
the inertial equations, the initial condition at time zero on the open domain, and the
Dirichlet condition on its topological frontier. Two such problems with equal Reynolds
numbers and domains, and data agreeing on the domain and its frontier, respectively, have
exactly the same solution predicate.

Sources: G. K. Batchelor, *An Introduction to Fluid Dynamics* (1967), §4.7, pp. 211–216,
https://doi.org/10.1017/CBO9780511800955; D. Tong, *Fluid Mechanics*, Chapter 3, §3.3.1,
eq. (3.17), https://www.damtp.cam.ac.uk/user/tong/fluids/fluids.pdf. -/
public theorem_wanted navier_stokes_nondimensionalization
    (L U ρ ν : ℝ) (hL : 0 < L) (hU : 0 < U) (hρ : 0 < ρ) (hν : 0 < ν)
    (Ω : Set Space) (hΩ : IsOpen Ω)
    (u : ℝ × Space → Space) (p Φ : ℝ × Space → ℝ)
    (hu : ContDiffOn ℝ 2 u (Set.univ ×ˢ Ω))
    (hp : ContDiffOn ℝ 2 p (Set.univ ×ˢ Ω))
    (hΦ : ContDiffOn ℝ 2 Φ (Set.univ ×ˢ Ω))
    (hNS : ∀ t x, x ∈ Ω →
      ρ • acceleration u t x = -gradient (fun y => p (t, y) + ρ * Φ (t, y)) x +
        (ρ * ν) • Laplacian.laplacian (fun y => u (t, y)) x)
    (hdiv : ∀ t x, x ∈ Ω → divergence u t x = 0) :
    let μ := ρ * ν
    let Re := U * L / ν
    let Ωstar : Set Space := {x | L • x ∈ Ω}
    let F : ℝ × Space → ℝ × Space := fun z => ((L / U) * z.1, L • z.2)
    let ustar : ℝ × Space → Space := fun z => U⁻¹ • u (F z)
    let pstar : ℝ × Space → ℝ := fun z => (p (F z) + ρ * Φ (F z)) / (ρ * U ^ 2)
    let pvstar : ℝ × Space → ℝ := fun z => (p (F z) + ρ * Φ (F z)) / (μ * U / L)
    (0 < μ ∧ 0 < Re ∧ Re = ρ * U * L / μ) ∧
    IsOpen Ωstar ∧
    (ContDiffOn ℝ 2 ustar (Set.univ ×ˢ Ωstar) ∧
      ContDiffOn ℝ 2 pstar (Set.univ ×ˢ Ωstar) ∧
      ContDiffOn ℝ 2 pvstar (Set.univ ×ˢ Ωstar)) ∧
    (∀ t x, x ∈ Ωstar →
      acceleration ustar t x = -gradient (fun y => pstar (t, y)) x +
        Re⁻¹ • Laplacian.laplacian (fun y => ustar (t, y)) x ∧
      divergence ustar t x = 0) ∧
    (∀ z, pvstar z = Re * pstar z) ∧
    (∀ t x, x ∈ Ωstar →
      Re • acceleration ustar t x = -gradient (fun y => pvstar (t, y)) x +
        Laplacian.laplacian (fun y => ustar (t, y)) x ∧ divergence ustar t x = 0) ∧
    (∀ (a : Space → Space) (b : ℝ × Space → Space),
      (∀ x ∈ Ω, u (0, x) = a x) →
      (∀ t x, x ∈ frontier Ω → u (t, x) = b (t, x)) →
      dimensionlessIBVP Re Ωstar (fun x => U⁻¹ • a (L • x))
        (fun z => U⁻¹ • b (F z)) ustar pstar) ∧
    (∀ (R₂ : ℝ) (Ω₂ : Set Space) (a₁ a₂ : Space → Space)
        (b₁ b₂ : ℝ × Space → Space),
      R₂ = Re → Ω₂ = Ωstar → Set.EqOn a₁ a₂ Ωstar →
      (∀ t x, x ∈ frontier Ωstar → b₁ (t, x) = b₂ (t, x)) →
      ∀ (v : ℝ × Space → Space) (q : ℝ × Space → ℝ),
        dimensionlessIBVP Re Ωstar a₁ b₁ v q ↔ dimensionlessIBVP R₂ Ω₂ a₂ b₂ v q)

end WantedExt.Physics.NavierStokesNondimensionalizationWanted
