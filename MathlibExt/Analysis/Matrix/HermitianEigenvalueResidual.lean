/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Eigenspace.Basic

import MathlibExt.Analysis.InnerProductSpace.BauerFike

/-!
# Residual bound for eigenvalues of a Hermitian matrix

For a finite complex Hermitian matrix `A`, a unit Euclidean vector `u`, and any `μ : ℂ`, the
residual `r = A u - μ • u` bounds the distance from `μ` to some eigenvalue of `A`. The perturbation
`E = -r uᴴ` has operator norm `‖r‖` and gives `A + E` the eigenpair `(μ, u)`. The proof applies the
attained Bauer–Fike bound for normal operators to this perturbation.

## References

* Yousef Saad, *Numerical Methods for Large Eigenvalue Problems*, revised edition, SIAM, 2011,
  §3.2.1, Theorem 3.6, p. 59, and §3.2.2, Corollary 3.3, equation (3.23), p. 61.
  https://www-users.cse.umn.edu/~saad/eig_book_2ndEd.pdf
* F. L. Bauer and C. T. Fike, *Norms and exclusion theorems*, Numerische Mathematik 2 (1960),
  137–141, for the perturbation bound used in `MathlibExt.Analysis.InnerProductSpace.BauerFike`.
-/

public section

open InnerProductSpace Module.End

namespace Matrix.IsHermitian

/-- **Residual bound for eigenvalues of a Hermitian matrix.** Let `A` be a Hermitian complex square
matrix indexed by a finite type with decidable equality. Let `T` be its action on Euclidean space,
`u` a vector of Euclidean norm one, and `μ` any complex scalar. Put `r = T u - μ • u`. There is an
eigenvalue `λ` of `T` with `‖λ - μ‖ ≤ ‖r‖`. Moreover, the perturbation `E = -r uᴴ`, acting by
`x ↦ -⟪u, x⟫ • r`, has Euclidean operator norm `‖r‖`, and `u` is an eigenvector of `T + E` at `μ`.
The unit-vector hypothesis is impossible for the empty index type; the perturbation is zero if
`r = 0`.

Source for the bound: Yousef Saad, *Numerical Methods for Large Eigenvalue Problems*, revised
edition, SIAM, 2011, §3.2.2, Corollary 3.3, equation (3.23), p. 61, the Hermitian case of §3.2.1,
Theorem 3.6, p. 59. -/
theorem exists_eigenvalue_norm_sub_le_residual {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (u : EuclideanSpace ℂ n) (hu : ‖u‖ = 1) (μ : ℂ) :
    let T := toEuclideanCLM (𝕜 := ℂ) A
    let r := T u - μ • u
    let E := -rankOne ℂ r u
    (∃ lam, HasEigenvalue T.toLinearMap lam ∧ ‖lam - μ‖ ≤ ‖r‖) ∧
      HasEigenvector (T + E).toLinearMap μ u ∧ ‖E‖ = ‖r‖ := by
  intro T r E
  have hu₀ : u ≠ 0 := by
    intro h
    simp [h] at hu
  have : Nontrivial (EuclideanSpace ℂ n) := nontrivial_of_ne u 0 hu₀
  have hT : IsSelfAdjoint T := by
    change star (toEuclideanCLM (𝕜 := ℂ) A) = toEuclideanCLM (𝕜 := ℂ) A
    rw [← map_star, show star A = A from hA]
  have : IsStarNormal T := hT.isStarNormal
  have hEu : E u = -r := by simp [E, hu]
  have hE : ‖E‖ = ‖r‖ := by simp [E, hu]
  have hvec : HasEigenvector (T + E).toLinearMap μ u := by
    refine hasEigenvector_iff.mpr ⟨mem_eigenspace_iff.mpr ?_, hu₀⟩
    change T u + E u = μ • u
    rw [hEu, ← sub_eq_add_neg]
    exact sub_sub_cancel _ _
  have hμ : μ ∈ spectrum ℂ (T + E) := by
    rw [ContinuousLinearMap.spectrum_eq]
    exact (hasEigenvalue_of_hasEigenvector hvec).mem_spectrum
  obtain ⟨lam, hlam, hdist⟩ :=
    MathlibExt.Analysis.InnerProductSpace.BauerFike.exists_mem_spectrum_norm_sub_le hμ
  rw [ContinuousLinearMap.spectrum_eq] at hlam
  refine ⟨⟨lam, HasEigenvalue.of_mem_spectrum hlam, ?_⟩, hvec, hE⟩
  rwa [norm_sub_rev, ← hE]

end Matrix.IsHermitian
