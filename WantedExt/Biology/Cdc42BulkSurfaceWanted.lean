/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.Cdc42BulkSurface
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

namespace WantedExt.Biology.Cdc42BulkSurfaceWanted

open MeasureTheory Domains.Biology.Dynamics.Cdc42BulkSurface

/-- **Mass conservation in the bulk-surface Cdc42 model.** Mass conservation for the
bulk-surface Cdc42 model on the ball `Ω = {‖x‖ < R}` with membrane `Γ = {‖x‖ = R}`,
for arbitrary reaction terms `F(A,I)` and `Q(A,I,G)`.
The cytosolic species satisfies `∂t G = DG Δ G` and the outward-flux condition
`-DG ∇G · n = Q`; the membrane species satisfy `∂t A = F + DA ΔΓ A` and
`∂t I = -F + Q + DI ΔΓ I`. All three diffusion coefficients and the radius are
positive. The total bulk plus membrane mass has derivative zero at every time in
an open time set `T`.

This is the classical-solution formulation: `G`, `A`, and `I` are represented by
jointly `C²` ambient extensions on `T × ℝ³`, with only their bulk or membrane
restrictions entering the model. This sufficient regularity makes the mass integrals
finite and permits differentiation under them on the compact spatial closures.
No particular kinetics or unproved prerequisite is assumed. In particular, the
source's `F = k₂ I - k₋₂ A + k₃ A² I` and
`Q = k₁ G (kmax - (A + I)) - k₋₁ I` are instances.

Source: J. Borgqvist, A. Malik, C. Lundholm, A. Logg, P. Gerlee, and M. Cvijovic,
"Cell polarisation in a bulk-surface model can be driven by both classic and
non-classic Turing instability", npj Systems Biology and Applications 7, 13 (2021),
Results, "The reaction–diffusion model of Cdc42 activation", equations (1)–(3) and the
mass-conservation computation after (3);
https://doi.org/10.1038/s41540-021-00173-x. -/
public theorem_wanted totalMass_hasDerivAt_zero
    (R DG DA DI : ℝ) (hR : 0 < R)
    (hDG : 0 < DG) (hDA : 0 < DA) (hDI : 0 < DI)
    (T : Set ℝ) (hT : IsOpen T)
    (G A I : ℝ → Space → ℝ)
    (hG : ContDiffOn ℝ 2 (Function.uncurry G) (T ×ˢ Set.univ))
    (hA : ContDiffOn ℝ 2 (Function.uncurry A) (T ×ˢ Set.univ))
    (hI : ContDiffOn ℝ 2 (Function.uncurry I) (T ×ˢ Set.univ))
    (F : ℝ → ℝ → ℝ) (Q : ℝ → ℝ → ℝ → ℝ)
    (hBulk : ∀ t ∈ T, ∀ x ∈ Metric.ball (0 : Space) R,
      HasDerivAt (fun s => G s x) (DG * Laplacian.laplacian (G t) x) t)
    (hFlux : ∀ t ∈ T, ∀ x ∈ Metric.sphere (0 : Space) R,
      -DG * fderiv ℝ (G t) x (R⁻¹ • x) = Q (A t x) (I t x) (G t x))
    (hActive : ∀ t ∈ T, ∀ x ∈ Metric.sphere (0 : Space) R,
      HasDerivAt (fun s => A s x)
        (F (A t x) (I t x) + DA * surfaceLaplacian R (A t) x) t)
    (hInactive : ∀ t ∈ T, ∀ x ∈ Metric.sphere (0 : Space) R,
      HasDerivAt (fun s => I s x)
        (-F (A t x) (I t x) + Q (A t x) (I t x) (G t x) +
          DI * surfaceLaplacian R (I t) x) t) :
    ∀ t ∈ T, HasDerivAt (totalMass R G A I) 0 t

/-- **Nondimensionalisation of the bulk-surface Cdc42 model.** Let the parameters be positive and
`s = √(k₃ / k₋₂)`. Rescale time by `τ = D_A t / R²` and position by `y = x / R`, and set
`u(τ, y) = s A(R² τ / D_A, R y)`, `v(τ, y) = s I(R² τ / D_A, R y)` and
`V(τ, y) = R s G(R² τ / D_A, R y)`. Then `G`, `A` and `I` solve the bulk-surface model on the time
set `T` if and only if `V`, `u` and `v` solve the dimensionless model, with the parameters
`Parameters.toDimensionless`, on the time set `{τ | R² τ / D_A ∈ T}`.

The source's Table 1 prints the cytosolic state as `V = (G / R) s` and `c₁` without the factor
`1 / R` of `Parameters.toDimensionless`; this statement uses `V = G R s` and that `c₁`.

Source: [J. Borgqvist et al., *Cell polarisation in a bulk-surface model can be driven by both
classic and non-classic Turing instability* (Results, (3)–(4) and Table 1)][borgqvist2021cell]. -/
public theorem_wanted isSolution_iff_isDimensionlessSolution (p : Parameters) (hp : p.Positive)
    (T : Set ℝ) (G A I : ℝ → Space → ℝ) :
    IsSolution p T G A I ↔
      IsDimensionlessSolution p.toDimensionless ((fun τ => p.R ^ 2 * τ / p.DA) ⁻¹' T)
        (fun τ y => p.R * Real.sqrt (p.k₃ / p.km₂) * G (p.R ^ 2 * τ / p.DA) (p.R • y))
        (fun τ y => Real.sqrt (p.k₃ / p.km₂) * A (p.R ^ 2 * τ / p.DA) (p.R • y))
        (fun τ y => Real.sqrt (p.k₃ / p.km₂) * I (p.R ^ 2 * τ / p.DA) (p.R • y))

end WantedExt.Biology.Cdc42BulkSurfaceWanted
