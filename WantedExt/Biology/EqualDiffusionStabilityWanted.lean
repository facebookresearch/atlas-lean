/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.Calculus.Jacobian
public import MathlibExt.LinearAlgebra.Matrix.MMatrix

/-!
# Equal diffusion rates exclude diffusion-driven instability

For the `n`-component reaction–diffusion system `∂ₜ u = D ∇² u + f(u)` with diagonal diffusion
matrix `D = diag(D₁, …, Dₙ)` and a homogeneous equilibrium `P` (`f(P) = 0`) that is stable
without diffusion, a Fourier mode with `|k|² = μ > 0` evolves under `J - μ D`, where `J` is the
Jacobian of `f` at `P`. If all diffusion rates are equal, `J - μ D` is again stable for every
`μ > 0`, so there is no neutral mode, no crossing and no growing mode. For two species the
diffusion-driven instability that unequal rates can produce is
`MathlibExt.Biology.Dynamics.TuringPatterns.turing_instability`.
-/

@[expose] public section

namespace WantedExt.Biology.EqualDiffusionStabilityWanted

open Matrix

/-- **Equal diffusion rates exclude diffusion-driven instability** (Villar-Sepúlveda–Champneys
2023, Theorem 3). Let `f : ℝⁿ → ℝⁿ` be the reaction term of `∂ₜ u = D ∇² u + f(u)`,
differentiable at a homogeneous equilibrium `P` (`f(P) = 0`), and let `J` be the Jacobian matrix
of `f` at `P`. Suppose `P` is stable without diffusion: every complex eigenvalue of `J` has
negative real part (`J` is Hurwitz). Let `D = diag(D₁, …, Dₙ)` with `D₁ = ⋯ = Dₙ = δ ≥ 0`. Then
for every `μ > 0` (the squared wavenumber `|k|²` of a Fourier mode):

* every eigenvalue of `J - μ D` has negative real part (`J - μ D` is Hurwitz);
* there is no neutral mode: no Turing neutral mode (`det (J - μ D) ≠ 0`, i.e. `0` is not an
  eigenvalue) and no wave neutral mode (no eigenvalue `i ω` with real `ω ≠ 0`; since the
  spectrum of a real matrix is closed under conjugation this excludes the pair `± i ω`); in
  particular there is no crossing, which is a neutral mode;
* there is no growing mode: no real eigenvalue with positive real part (Turing instability) and
  no nonreal eigenvalue with positive real part (wave instability).

Eigenvalues are the complex spectrum of the complexified matrix, as in `Matrix.IsHurwitz`. The
source assumes smooth kinetics; only differentiability at `P` is assumed here.

Source: E. Villar-Sepúlveda and A. R. Champneys, *General conditions for Turing and wave
instabilities in reaction–diffusion systems*, J. Math. Biol. 86 (2023), 39, Section 4,
Theorem 3, doi:10.1007/s00285-023-01870-3. -/
theorem_wanted isHurwitz_sub_smul_diagonal_of_forall_eq {n : ℕ}
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (P : Fin n → ℝ) (hf : DifferentiableAt ℝ f P)
    (hP : f P = 0) {J : Matrix (Fin n) (Fin n) ℝ}
    (hJ : MetaMathlibExt.jacobianMatrix f P = J) (hstab : J.IsHurwitz)
    (D : Fin n → ℝ) (δ : ℝ) (hδ : 0 ≤ δ) (hD : ∀ i, D i = δ)
    (μ : ℝ) (hμ : 0 < μ) :
    (J - μ • diagonal D).IsHurwitz ∧
      (J - μ • diagonal D).det ≠ 0 ∧
      (∀ ω : ℝ, ω ≠ 0 →
        (ω : ℂ) * Complex.I ∉ spectrum ℂ ((J - μ • diagonal D).map (algebraMap ℝ ℂ))) ∧
      (∀ z ∈ spectrum ℂ ((J - μ • diagonal D).map (algebraMap ℝ ℂ)),
        z.im = 0 → ¬ 0 < z.re) ∧
      (∀ z ∈ spectrum ℂ ((J - μ • diagonal D).map (algebraMap ℝ ℂ)),
        z.im ≠ 0 → ¬ 0 < z.re)

end WantedExt.Biology.EqualDiffusionStabilityWanted
