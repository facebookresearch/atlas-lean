/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.LinearAlgebra.Matrix.Factorizations.Polar
public import MathlibExt.LinearAlgebra.Matrix.LowRankRecovery
public import MathlibExt.LinearAlgebra.Matrix.SpectralNuclearDuality

/-!
# Duality of the spectral and nuclear norms

The wanted statements use the Euclidean operator norm, the existing nuclear norm (the sum of
singular values), and the canonical rectangular polar factor. They distinguish the compact
polar factor from the product of all columns of a thin SVD. The positive-radius optimizer
characterization is stated separately from the already proved zero-radius case.

## References

* J. Bernstein and L. Newhouse, *Old Optimizer, New Norm: An Anthology*,
  [arXiv:2409.20325v2](https://arxiv.org/abs/2409.20325v2), Proposition 5 and Appendix B,
  equations (48)–(49) (duality and attainment by a thin SVD product).
* T. Pethick et al., *Training Deep Learning Models with Norm-Constrained LMOs*, ICML 2025,
  [arXiv:2502.07529v2](https://arxiv.org/abs/2502.07529v2), equation (2) and Table 1
  (linear minimization over a spectral norm ball).
* B. Recht, M. Fazel, and P. A. Parrilo, *Guaranteed Minimum-Rank Solutions of Linear Matrix
  Equations via Nuclear Norm Minimization*, SIAM Review 52 (2010), 471–501,
  [arXiv:0706.4138v1](https://arxiv.org/abs/0706.4138v1), §2, Proposition 2.1 and equation (2.9).
  The subdifferential formula (credited there to Watson) gives the full optimizer set for the
  dual pairing. The squared Frobenius norm identity and the least-norm conclusion are derived
  in the planned article.
-/

set_option autoImplicit false

namespace MathlibExt.LinearAlgebra.SpectralNuclearDuality

open _root_.Matrix MathlibExt.LinearAlgebra.Matrix.LowRankRecovery
open scoped Matrix.Norms.L2Operator

variable {m n : ℕ}

/-- The nuclear norm is the greatest Frobenius pairing value on the closed spectral unit ball.
The canonical polar factor is feasible and attains that value. -/
theorem_wanted spectral_nuclear_duality (hm : 0 < m) (hn : 0 < n)
    (G : Matrix (Fin m) (Fin n) ℝ) :
    IsGreatest (frobeniusPairing G '' spectralBall (Fin m) (Fin n) 1) (nuclearNorm G) ∧
    G.polarFactor ∈ spectralBall (Fin m) (Fin n) 1 ∧
    frobeniusPairing G G.polarFactor = nuclearNorm G

/-- For a thin singular value decomposition of a real rectangular matrix, the product of the
left singular frame and the transpose of the right frame also attains the dual norm. The
hypotheses allow arbitrary ordering of the nonnegative singular values. -/
theorem_wanted thin_svd_product_attains (hm : 0 < m) (hn : 0 < n)
    {G : Matrix (Fin m) (Fin n) ℝ}
    (U : Matrix (Fin m) (Fin (min m n)) ℝ) (V : Matrix (Fin n) (Fin (min m n)) ℝ)
    (σ : Fin (min m n) → ℝ) (hσ : ∀ i, 0 ≤ σ i)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hG : G = U * diagonal σ * Vᵀ) :
    U * Vᵀ ∈ spectralBall (Fin m) (Fin n) 1 ∧
    frobeniusPairing G (U * Vᵀ) = nuclearNorm G

/-- For `ρ ≥ 0` and a real `m × n` matrix with `m, n ≥ 1`, the negative polar factor scaled
by `ρ` minimizes the trace pairing on the closed spectral ball of radius `ρ`. The least value
is minus `ρ` times the nuclear norm. At positive radius this minimizer is unique exactly when
the matrix has full rank. At zero radius use `spectralMinimizers_zero_radius`. -/
theorem_wanted spectral_ball_linear_minimization (hm : 0 < m) (hn : 0 < n)
    (G : Matrix (Fin m) (Fin n) ℝ) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    (-ρ) • G.polarFactor ∈ spectralMinimizers G ρ ∧
    IsLeast (frobeniusPairing G '' spectralBall (Fin m) (Fin n) ρ) (-ρ * nuclearNorm G) ∧
    (0 < ρ → ((spectralMinimizers G ρ).Subsingleton ↔ G.rank = min m n))

/-- Let `G` be a real `m × n` matrix of rank `r`, with `m, n ≥ 1`, and let `ρ > 0`.
Suppose `U₀` and `V₀` have orthonormal columns, with `m - r` and `n - r` columns respectively,
and satisfy `Gᵀ * U₀ = 0` and `G * V₀ = 0`. The minimizers of the trace pairing with `G`
over the closed spectral ball of radius `ρ` are exactly `-ρ` times the sum of the canonical
polar factor of `G` and `U₀ * Z * V₀ᵀ`, as `Z` ranges over real `(m - r) × (n - r)`
matrices with spectral norm at most one. -/
theorem_wanted spectral_minimizers_eq_complement_image (hm : 0 < m) (hn : 0 < n)
    (G : Matrix (Fin m) (Fin n) ℝ) (ρ : ℝ) (hρ : 0 < ρ)
    (U₀ : Matrix (Fin m) (Fin (m - G.rank)) ℝ)
    (V₀ : Matrix (Fin n) (Fin (n - G.rank)) ℝ)
    (hU : U₀ᵀ * U₀ = 1) (hV : V₀ᵀ * V₀ = 1) (hleft : Gᵀ * U₀ = 0)
    (hright : G * V₀ = 0) :
    spectralMinimizers G ρ =
      (fun Z ↦ (-ρ) • (G.polarFactor + U₀ * Z * V₀ᵀ)) ''
        spectralBall (Fin (m - G.rank)) (Fin (n - G.rank)) 1

/-- Let `G` be a real `m × n` matrix of rank `r`, with `m, n ≥ 1`. Suppose `U₀` and `V₀`
have orthonormal columns, with `m - r` and `n - r` columns respectively, and satisfy
`Gᵀ * U₀ = 0` and `G * V₀ = 0`. For every real `(m - r) × (n - r)` matrix `Z`, the
squared Frobenius norm of the canonical polar factor of `G` plus `U₀ * Z * V₀ᵀ` is `r`
plus the squared Frobenius norm of `Z`. The self-pairings are the traces of `Tᵀ * T`
and `Zᵀ * Z`, where `T` denotes that sum. -/
theorem_wanted polar_complement_frobenius_sq (hm : 0 < m) (hn : 0 < n)
    (G : Matrix (Fin m) (Fin n) ℝ)
    (U₀ : Matrix (Fin m) (Fin (m - G.rank)) ℝ)
    (V₀ : Matrix (Fin n) (Fin (n - G.rank)) ℝ)
    (Z : Matrix (Fin (m - G.rank)) (Fin (n - G.rank)) ℝ)
    (hU : U₀ᵀ * U₀ = 1) (hV : V₀ᵀ * V₀ = 1) (hleft : Gᵀ * U₀ = 0)
    (hright : G * V₀ = 0) :
    let T := G.polarFactor + U₀ * Z * V₀ᵀ
    frobeniusPairing T T = (G.rank : ℝ) + frobeniusPairing Z Z

/-- Among all spectral-ball minimizers at positive radius, the negative scaled polar factor
is the unique one of least Frobenius norm. The minimum of the squared norms is `ρ² * rank G`. -/
theorem_wanted polar_factor_is_unique_least_frobenius_minimizer (hm : 0 < m) (hn : 0 < n)
    (G : Matrix (Fin m) (Fin n) ℝ) (ρ : ℝ) (hρ : 0 < ρ) :
    (-ρ) • G.polarFactor ∈ spectralMinimizers G ρ ∧
    ∀ T ∈ spectralMinimizers G ρ,
      ρ ^ 2 * (G.rank : ℝ) ≤ frobeniusPairing T T ∧
      (frobeniusPairing T T = ρ ^ 2 * (G.rank : ℝ) ↔ T = (-ρ) • G.polarFactor)

end MathlibExt.LinearAlgebra.SpectralNuclearDuality
