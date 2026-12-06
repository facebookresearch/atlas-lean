/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import MathlibExt.LinearAlgebra.Matrix.HermitianTraceExp
public import MathlibExt.LinearAlgebra.Matrix.RealSVD

@[expose] public section

namespace MathlibExt.Probability.MatrixExponentialApproximateEigenpairsWanted

open Matrix

/-- **Matrix exponential error from approximate eigenpairs.** For a real symmetric negative
semidefinite matrix `S`, an invertible real matrix `V`, and a real diagonal matrix `Λ`, the
similarity approximation `X_A(t) = V exp(tΛ) V⁻¹` and the transpose approximation
`X_B(t) = V exp(tΛ) Vᵀ` satisfy the residual and Gram-defect error bounds below for every
`t ≥ 0`, using the Euclidean operator norm. Their initial values are `I` and `VVᵀ`, and the
two Gram defects have equal norms. Equality `X_B(t) = exp(tVΛVᵀ)` for all `t ≥ 0` is equivalent
to orthogonality of `V`. When the Gram defect has norm less than one, the stated bounds on
`V`, its inverse, and their condition number hold. The largest eigenvalue bounds concern the
generator `VΛVᵀ`. The finite nonempty index type expresses positive dimension, and `Λ` is
parameterized by its real diagonal entries `d`.

Sources: C. Moler and C. Van Loan, *Nineteen Dubious Ways to Compute the Exponential of a
Matrix, Twenty-Five Years Later*, SIAM Review 45 (2003), 3–49, Section 2 and Method 14
(similarity and eigenvector conditioning); the residual and Gram-defect estimates are derived
in the ATLAS page *Matrix exponential error from approximate eigenpairs*. G. H. Golub and
C. F. Van Loan, *Matrix Computations*, 4th ed., Johns Hopkins University Press (2013),
Theorem 2.4.1 (real singular value decomposition). -/
public theorem_wanted matrix_exp_approximate_eigenpairs
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (S V : Matrix ι ι ℝ) (d : ι → ℝ)
    (_hS : (-S).PosSemidef) (_hV : IsUnit V) :
    let Λ := Matrix.diagonal d
    let norm₂ := fun A : Matrix ι ι ℝ => ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) A‖
    let R := S * V - V * Λ
    let E := Vᵀ * V - 1
    let κ := norm₂ V * norm₂ V⁻¹
    let lambdaPlus := max 0 (Finset.univ.sup' Finset.univ_nonempty d)
    let X_A := fun t : ℝ => V * NormedSpace.exp (t • Λ) * V⁻¹
    let X_B := fun t : ℝ => V * NormedSpace.exp (t • Λ) * Vᵀ
    let hG : (V * Λ * Vᵀ).IsHermitian := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.isHermitian_mul_mul_conjTranspose V (Matrix.isHermitian_diagonal d)
    (∀ t : ℝ, 0 ≤ t →
      norm₂ (NormedSpace.exp (t • S) - X_A t) ≤
        t * norm₂ R * norm₂ V⁻¹ * κ * Real.exp (t * lambdaPlus) ∧
      norm₂ (NormedSpace.exp (t • S) - X_B t) ≤
        (t * norm₂ R * norm₂ V⁻¹ + norm₂ E) * κ * Real.exp (t * lambdaPlus)) ∧
    X_A 0 = 1 ∧
    X_B 0 = V * Vᵀ ∧
    norm₂ (1 - V * Vᵀ) = norm₂ E ∧
    ((∀ t : ℝ, 0 ≤ t → X_B t = NormedSpace.exp (t • (V * Λ * Vᵀ))) ↔
      V ∈ Matrix.orthogonalGroup ι ℝ) ∧
    hG.lambdaMax ≤ lambdaPlus * norm₂ V ^ 2 ∧
    (norm₂ E < 1 →
      norm₂ V ≤ Real.sqrt (1 + norm₂ E) ∧
      norm₂ V⁻¹ ≤ (Real.sqrt (1 - norm₂ E))⁻¹ ∧
      κ ≤ Real.sqrt ((1 + norm₂ E) / (1 - norm₂ E)) ∧
      hG.lambdaMax ≤ lambdaPlus * (1 + norm₂ E))

end MathlibExt.Probability.MatrixExponentialApproximateEigenpairsWanted
