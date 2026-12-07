/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Normed.Unbundled.AlgebraNorm

@[expose] public section

namespace WantedExt.Biology.MatrixExponentialDerivativeWanted

open scoped Matrix.Norms.L2Operator

/-- The error in approximating the derivative with respect to the perturbation parameter
of `exp (t • (Q + ε • J))` at `ε = 0` by `t • (exp (t • Q) * J)`. -/
noncomputable def derivativeError (d : ℕ) (Q J : Matrix (Fin d) (Fin d) ℝ)
    (t : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  deriv (fun ε : ℝ => NormedSpace.exp (t • (Q + ε • J))) 0 -
    t • (NormedSpace.exp (t • Q) * J)

/-- The affine correction to the first-order matrix exponential derivative has an
exponentially decaying error, with the explicit constant displayed below, in any
submultiplicative matrix norm (`AlgebraNorm`). The second clause is its Euclidean
operator-norm refinement for a symmetric nonpositive matrix with a zero eigenvalue
and nonzero eigenvalue magnitudes between `μ₁ * d` and `μ₂ * d`.

In the symmetric clause, `Q * Qplus * Q = Q`, together with the shared commuting and
reflexive inverse conditions, specifies the Moore–Penrose inverse. The dimension and
spectral constants are positive. The primary clause also covers empty matrices.

The second constant correction has a positive sign: the negative sign printed in
Theorem 1, Eq. (24), contradicts the source's Eq. (18) on the `P₀ J P₁` block.

Source: G. Didier, N. E. Glatt-Holtz, A. J. Holbrook, A. F. Magee and M. A. Suchard,
"On the surprising effectiveness of a simple matrix exponential derivative approximation,
with application to global SARS-CoV-2", Proceedings of the National Academy of Sciences
121 (2024), e2318989121, Theorem 1 with Remark 1 and Theorem 2, Eq. (39).
https://doi.org/10.1073/pnas.2318989121 -/
public theorem_wanted affine_corrected_error_bound (d : ℕ)
    (Q J Qplus : Matrix (Fin d) (Fin d) ℝ)
    (hginv : Qplus * Q * Qplus = Qplus)
    (hcomm : Q * Qplus = Qplus * Q)
    (hleft : ∀ τ : ℝ, NormedSpace.exp (τ • Q) * (1 - Qplus * Q) = 1 - Qplus * Q)
    (hright : ∀ τ : ℝ, (1 - Q * Qplus) * NormedSpace.exp (τ • Q) = 1 - Q * Qplus) :
    (∀ (N : AlgebraNorm ℝ (Matrix (Fin d) (Fin d) ℝ)) (C₀ κ : ℝ)
      (hC₀ : 0 < C₀) (hκ : 0 < κ)
      (hdecay : ∀ τ : ℝ, 0 ≤ τ → N (Q * NormedSpace.exp (τ • Q)) ≤
        C₀ * Real.exp (-κ * τ)) (t : ℝ) (ht : 0 ≤ t),
      N (Qplus * J * (1 - Q * Qplus) + (1 - Qplus * Q) * J * Qplus +
        t • ((1 - Qplus * Q) * J * Q * Qplus) + derivativeError d Q J t) ≤
        (C₀ * (N ((1 - Qplus * Q) * J * Qplus ^ 2) +
          N (Qplus ^ 2 * J * (1 - Q * Qplus)) + N (Qplus * J)) +
          C₀ ^ 2 * N (Qplus * J * Qplus)) * (1 + t) * Real.exp (-κ * t)) ∧
    (∀ (hQ : Q.IsHermitian) (μ₁ μ₂ : ℝ) (hd : 0 < d)
      (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hinner : Q * Qplus * Q = Q)
      (hzero : ∃ i, hQ.eigenvalues i = 0)
      (hnonpos : ∀ i, hQ.eigenvalues i ≤ 0)
      (hgap : ∀ i, hQ.eigenvalues i ≠ 0 →
        μ₁ * (d : ℝ) ≤ |hQ.eigenvalues i| ∧ |hQ.eigenvalues i| ≤ μ₂ * (d : ℝ))
      (t : ℝ) (ht : 0 ≤ t),
      ‖t • ((1 - Qplus * Q) * J * Q * Qplus) + derivativeError d Q J t‖ ≤
        (μ₂ / μ₁ ^ 2 * (2 / (d : ℝ) + μ₁ + μ₂) * (1 + t) *
          Real.exp (-t * μ₁ * (d : ℝ)) + 2 / (μ₁ * (d : ℝ))) * ‖J‖)

end WantedExt.Biology.MatrixExponentialDerivativeWanted
