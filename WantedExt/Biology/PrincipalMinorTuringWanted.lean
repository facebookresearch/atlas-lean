/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.LinearAlgebra.Matrix.MMatrix
public import Domains.Biology.Dynamics.TuringPatterns

/-! # Principal-minor signs exclude Turing bifurcations

For an `n`-component reaction-diffusion system `∂ₜ u = D ∇² u + f(u)` with diagonal diffusion
matrix `D = diag(d₁, …, dₙ)`, `dᵢ ≥ 0`, linearized at a homogeneous equilibrium with Jacobian `J`,
the Fourier mode with `|k|² = μ > 0` evolves under `J - μ D`. This file states that sign
conditions on the principal minors of `J` keep `det (J - μ D)` away from zero, so no Turing
(zero-eigenvalue) neutral mode exists for any choice of diffusion rates, and any growing mode is
preceded by a wave (purely imaginary, nonzero) neutral mode. The two-species case of
diffusion-driven instability is `MathlibExt.Biology.Dynamics.TuringPatterns.turing_instability`.
-/

@[expose] public section

open Matrix

namespace WantedExt.Biology.PrincipalMinorTuringWanted

/-- **Principal-minor signs exclude Turing bifurcation** (Villar-Sepúlveda–Champneys 2023,
Theorem 1). Let `J` be a real `n × n` matrix that is stable without diffusion (`J.IsHurwitz`:
every complex eigenvalue has negative real part), and suppose `(-1)ᵏ M_{i₁ ⋯ iₖ} ≥ 0` for every
`k = 1, …, n - 1` and every increasing word `i₁ < ⋯ < iₖ`, where `M_{i₁ ⋯ iₖ}` is the principal
minor of `J` on rows and columns `i₁, …, iₖ` (the determinant of `J.submatrix w w` for the
strictly increasing `w : Fin k → Fin n`). Fix a diagonal diffusion matrix `D = diagonal d` with
`d ≥ 0` and let `μ > 0`. Then

* `(-1)ⁿ det (J - μ D) > 0`;
* hence `0` is not an eigenvalue of `J - μ D` (no Turing neutral mode), so for no choice of
  diffusion rates does a real eigenvalue reach or cross `0`: there is no Turing bifurcation;
* any growing mode can only arise after a wave neutral mode: if `J - μ D` has an eigenvalue with
  positive real part, then for the same `J` and `D` there are `ν` with `0 < ν < μ` and a real
  `ω ≠ 0` such that `± i ω` are eigenvalues of `J - ν D`.

Nothing further is claimed about wave neutral modes or wave instabilities.

The stability hypothesis enters through `(-1)ⁿ det J > 0`, the term of the principal-minor
expansion of `(-1)ⁿ det (J - μ D)` with no diffusion factor; the remaining terms are
nonnegative by the sign conditions. The last claim follows since the eigenvalues of `J - ν D`
depend continuously on `ν`, lie in the open left half-plane at `ν = 0`, and never equal `0`.

Sources: E. Villar-Sepúlveda and A. R. Champneys, *General conditions for Turing and wave
instabilities in reaction–diffusion systems*, J. Math. Biol. 86 (2023), 39,
https://doi.org/10.1007/s00285-023-01870-3, Section 2, Definition 1 and Theorem 1. -/
theorem_wanted neg_one_pow_mul_det_sub_smul_diagonal_pos {n : ℕ}
    (J : Matrix (Fin n) (Fin n) ℝ) (hJ : J.IsHurwitz)
    (hminor : ∀ k : ℕ, 1 ≤ k → k ≤ n - 1 → ∀ w : Fin k → Fin n, StrictMono w →
      0 ≤ (-1) ^ k * (J.submatrix w w).det)
    (d : Fin n → ℝ) (hd : ∀ i, 0 ≤ d i) (μ : ℝ) (hμ : 0 < μ) :
    0 < (-1) ^ n * (J - μ • diagonal d).det ∧
      (0 : ℂ) ∉ spectrum ℂ ((J - μ • diagonal d).map (algebraMap ℝ ℂ)) ∧
      ((∃ z ∈ spectrum ℂ ((J - μ • diagonal d).map (algebraMap ℝ ℂ)), 0 < z.re) →
        ∃ ν : ℝ, 0 < ν ∧ ν < μ ∧ ∃ ω : ℝ, ω ≠ 0 ∧
          (ω : ℂ) * Complex.I ∈ spectrum ℂ ((J - ν • diagonal d).map (algebraMap ℝ ℂ)) ∧
          -((ω : ℂ) * Complex.I) ∈ spectrum ℂ ((J - ν • diagonal d).map (algebraMap ℝ ℂ)))

end WantedExt.Biology.PrincipalMinorTuringWanted
