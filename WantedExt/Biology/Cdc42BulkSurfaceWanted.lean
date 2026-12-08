/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

namespace WantedExt.Biology.Cdc42BulkSurfaceWanted

open MeasureTheory

/-- The Euclidean three-dimensional cytosolic space. -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- The Laplace–Beltrami operator on the radius-`R` sphere, evaluated using a smooth
ambient extension `h`. At `‖x‖ = R > 0`, `n = x / R` is the outward unit normal and
`ΔΓ h = Δ h - D²h(n,n) - (2/R) Dh(n)`. -/
noncomputable def surfaceLaplacian (R : ℝ) (h : Space → ℝ) (x : Space) : ℝ :=
  let n := R⁻¹ • x
  Laplacian.laplacian h x - iteratedFDeriv ℝ 2 h x ![n, n] -
    (2 / R) * fderiv ℝ h x n

/-- Bulk mass plus membrane mass. The membrane area integral is parametrized by the
unit sphere with Mathlib's area measure and the radius-squared area scaling. -/
noncomputable def totalMass (R : ℝ) (G A I : ℝ → Space → ℝ) (t : ℝ) : ℝ :=
  (∫ x in Metric.ball (0 : Space) R, G t x) +
    R ^ 2 * ∫ y : Metric.sphere (0 : Space) 1,
      (A t (R • (y : Space)) + I t (R • (y : Space)))
      ∂(volume : Measure Space).toSphere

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
Results, "The reaction–diffusion model of Cdc42 activation", equations (1)–(2);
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

end WantedExt.Biology.Cdc42BulkSurfaceWanted
