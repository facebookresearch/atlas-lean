/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.MMatrix
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Matrices that are diagonal outside one row

Let `M` be a square matrix whose rows other than row `i` vanish off the diagonal: `M k l = 0`
whenever `k ≠ i` and `l ≠ k`. Listing the index `i` first makes `M` upper triangular, so its
determinant is the product of its diagonal entries, its characteristic polynomial is
`∏ k, (X - M k k)`, and, for a real matrix, its complex eigenvalues are its diagonal entries.
Jacobian matrices of Lotka–Volterra-type systems `x_k' = x_k g_k(x)`, with each `g_k`
differentiable, at a state whose only nonzero coordinate is `x_i` have this shape.

## Main results

* `Matrix.det_eq_prod_diag_of_offDiag_eq_zero`: `det M = ∏ k, M k k`.
* `Matrix.charpoly_eq_prod_of_offDiag_eq_zero`: `M.charpoly = ∏ k, (X - C (M k k))`.
* `Matrix.spectrum_map_eq_range_diag_of_offDiag_eq_zero`: the complex eigenvalues of a real
  such matrix are its diagonal entries.
* `Matrix.isHurwitz_iff_of_offDiag_eq_zero`: a real such matrix is Hurwitz iff every diagonal
  entry is negative.
-/

@[expose] public section

open Polynomial

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Determinant of a matrix that is diagonal outside one row.** Let `M` be a square matrix
over a commutative ring whose rows other than row `i` vanish off the diagonal: `M k l = 0`
whenever `k ≠ i` and `l ≠ k`. Then `det M = ∏ k, M k k`.

Source: derived here from the Leibniz formula (`Matrix.det_apply`), in which only the identity
permutation gives a nonzero term. -/
theorem det_eq_prod_diag_of_offDiag_eq_zero {R : Type*} [CommRing R] {M : Matrix ι ι R}
    (i : ι) (hM : ∀ k, k ≠ i → ∀ l, l ≠ k → M k l = 0) : M.det = ∏ k, M k k := by
  rw [← det_transpose, det_apply, Finset.sum_eq_single 1]
  · simp
  · intro σ _ hσ
    obtain ⟨k, hki, hk⟩ : ∃ k, k ≠ i ∧ σ k ≠ k := by
      by_contra h
      push Not at h
      refine hσ (Equiv.ext fun k => ?_)
      change σ k = k
      by_cases hk : k = i
      · subst hk
        by_contra hne
        exact hne (σ.injective (h (σ k) hne))
      · exact h k hk
    rw [Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hM k hki (σ k) hk]), smul_zero]
  · simp

/-- **Characteristic polynomial of a matrix that is diagonal outside one row.** Let `M` be a
square matrix over a commutative ring whose rows other than row `i` vanish off the diagonal:
`M k l = 0` whenever `k ≠ i` and `l ≠ k`. Then `M.charpoly = ∏ k, (X - C (M k k))`.

Source: derived here from `Matrix.det_eq_prod_diag_of_offDiag_eq_zero` applied to the
characteristic matrix `X - M`, which has the same shape. -/
theorem charpoly_eq_prod_of_offDiag_eq_zero {R : Type*} [CommRing R] {M : Matrix ι ι R}
    (i : ι) (hM : ∀ k, k ≠ i → ∀ l, l ≠ k → M k l = 0) :
    M.charpoly = ∏ k, (X - C (M k k)) := by
  rw [charpoly, det_eq_prod_diag_of_offDiag_eq_zero i fun k hk l hl => ?_]
  · simp [charmatrix_apply_eq]
  · rw [charmatrix_apply_ne _ _ _ (Ne.symm hl), hM k hk l hl, map_zero, neg_zero]

/-- **Eigenvalues of a real matrix that is diagonal outside one row.** Let `M` be a real square
matrix whose rows other than row `i` vanish off the diagonal: `M k l = 0` whenever `k ≠ i` and
`l ≠ k`. Then the complex eigenvalues of `M` are exactly its diagonal entries: the spectrum of
`M` in the complex matrices is `{M k k | k}`.

Source: derived here from `Matrix.charpoly_eq_prod_of_offDiag_eq_zero`. -/
theorem spectrum_map_eq_range_diag_of_offDiag_eq_zero {M : Matrix ι ι ℝ} (i : ι)
    (hM : ∀ k, k ≠ i → ∀ l, l ≠ k → M k l = 0) :
    spectrum ℂ (M.map (algebraMap ℝ ℂ)) = Set.range fun k => (M k k : ℂ) := by
  ext μ
  rw [mem_spectrum_iff_isRoot_charpoly,
    charpoly_eq_prod_of_offDiag_eq_zero i fun k hk l hl => by simp [hM k hk l hl],
    Polynomial.isRoot_prod]
  simp [sub_eq_zero, eq_comm]

/-- **Hurwitz criterion for a matrix that is diagonal outside one row.** Let `M` be a real
square matrix whose rows other than row `i` vanish off the diagonal: `M k l = 0` whenever
`k ≠ i` and `l ≠ k`. Then `M` is Hurwitz (every complex eigenvalue has negative real part) iff
every diagonal entry of `M` is negative.

Source: derived here from `Matrix.spectrum_map_eq_range_diag_of_offDiag_eq_zero`. -/
theorem isHurwitz_iff_of_offDiag_eq_zero {M : Matrix ι ι ℝ} (i : ι)
    (hM : ∀ k, k ≠ i → ∀ l, l ≠ k → M k l = 0) : M.IsHurwitz ↔ ∀ k, M k k < 0 := by
  rw [IsHurwitz, spectrum_map_eq_range_diag_of_offDiag_eq_zero i hM, Set.forall_mem_range]
  simp

end Matrix
