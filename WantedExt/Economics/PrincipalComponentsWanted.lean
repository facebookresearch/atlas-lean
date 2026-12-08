/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Trace
public import MathlibExt.Analysis.InnerProductSpace.KantorovichInequality

@[expose] public section

namespace WantedExt.Economics

open Matrix
open scoped Matrix.Norms.Frobenius

/-- **Principal components solve the factor least squares problem.** Let `X` be a real
`T × N` matrix and `1 ≤ r ≤ T`. Let `λ₁ ≥ ⋯ ≥ λ_T` be the eigenvalues of `X * Xᵀ`, as Mathlib's
`LinearMap.IsSymmetric.eigenvalues` orders them, and let `v₁, …, v_T` be an orthonormal family
in `ℝ^T` with `(X * Xᵀ) v_j = λ_j v_j` for every `j`. Let `F̃` be the `T × r` matrix with
columns `√T • v₁, …, √T • v_r`. Then:
1. for every `T × r` matrix `F` with `Fᵀ * F = T • 1`, the loadings `B̃ = T⁻¹ • (Fᵀ * X)` are
   the unique minimizer of the squared Frobenius norm `‖X - F * B‖²` over `r × N` matrices
   `B`, and `‖X - F * B̃‖² = tr(Xᵀ * X) - T⁻¹ * tr(Fᵀ * (X * Xᵀ) * F)`;
2. every such `F` has `tr(Fᵀ * (X * Xᵀ) * F) ≤ T * (λ₁ + ⋯ + λ_r)`, and `F̃ᵀ * F̃ = T • 1` with
   `tr(F̃ᵀ * (X * Xᵀ) * F̃) = T * (λ₁ + ⋯ + λ_r)`;
3. with `B̃ = T⁻¹ • (F̃ᵀ * X)`, `‖X - F̃ * B̃‖² ≤ ‖X - F * B‖²` for every such `F` and every `B`,
   and `‖X - F̃ * B̃‖² = tr(Xᵀ * X) - (λ₁ + ⋯ + λ_r)`.

Source: J. Bai, "Inferential theory for factor models of large dimensions", Econometrica
71(1):135–171 (2003), Section 2, https://doi.org/10.1111/1468-0262.00392, for the reduction
to maximizing `tr(Fᵀ X Xᵀ F)` under `Fᵀ F / T = I_r` and the principal-components solution. -/
theorem_wanted principal_components_solve_factor_least_squares
    (T N r : ℕ) (X : Matrix (Fin T) (Fin N) ℝ)
    (hr : 1 ≤ r) (hrT : r ≤ T)
    (v : Fin T → EuclideanSpace ℝ (Fin T)) (hv : Orthonormal ℝ v) :
    let S := (X * Xᵀ).toEuclideanLin
    let hS : S.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr
      (by simpa using Matrix.isHermitian_mul_conjTranspose_self X)
    let hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin T)) = T := by simp
    let lam := hS.eigenvalues hn
    ∀ (heig : ∀ j : Fin T, S (v j) = lam j • v j),
    let Fpc : Matrix (Fin T) (Fin r) ℝ :=
      fun t j => Real.sqrt (T : ℝ) * v (Fin.castLE hrT j) t
    let loading : Matrix (Fin T) (Fin r) ℝ → Matrix (Fin r) (Fin N) ℝ :=
      fun F => (T : ℝ)⁻¹ • (Fᵀ * X)
    let residual : Matrix (Fin T) (Fin r) ℝ → Matrix (Fin r) (Fin N) ℝ → ℝ :=
      fun F B => ‖X - F * B‖ ^ 2
    let topSum : ℝ := ∑ j : Fin r, lam (Fin.castLE hrT j)
    (∀ F : Matrix (Fin T) (Fin r) ℝ, Fᵀ * F = (T : ℝ) • 1 →
      (∀ B : Matrix (Fin r) (Fin N) ℝ, residual F (loading F) ≤ residual F B) ∧
      (∀ B : Matrix (Fin r) (Fin N) ℝ,
        residual F B = residual F (loading F) ↔ B = loading F) ∧
      residual F (loading F) =
        Matrix.trace (Xᵀ * X) - (T : ℝ)⁻¹ * Matrix.trace (Fᵀ * (X * Xᵀ) * F)) ∧
    ((∀ F : Matrix (Fin T) (Fin r) ℝ, Fᵀ * F = (T : ℝ) • 1 →
        Matrix.trace (Fᵀ * (X * Xᵀ) * F) ≤ (T : ℝ) * topSum) ∧
      Fpcᵀ * Fpc = (T : ℝ) • 1 ∧
      Matrix.trace (Fpcᵀ * (X * Xᵀ) * Fpc) = (T : ℝ) * topSum) ∧
    ((∀ F : Matrix (Fin T) (Fin r) ℝ, Fᵀ * F = (T : ℝ) • 1 →
        ∀ B : Matrix (Fin r) (Fin N) ℝ,
          residual Fpc (loading Fpc) ≤ residual F B) ∧
      residual Fpc (loading Fpc) = Matrix.trace (Xᵀ * X) - topSum)

end WantedExt.Economics
