/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.MetzlerWeakPerron
import Mathlib.Tactic

/-!
# Tests for the spectral bound of a Metzler matrix

* The nilpotent `W = !![0, 0; 1, 0]` is Metzler but reducible, so the Perron theorem for
  irreducible matrices does not apply. Its spectral bound is `0`, with the nonnegative
  eigenvector `(0, 1)`, which has a zero entry.
* The lower triangular `W = !![1, 0; 1, 2]` is Metzler and reducible, with eigenvalues `1` and
  `2`; its spectral bound is `2`, with eigenvector `(0, 1)`.
* The comparison bound: `!![0, 0; 1, 0]` lies entrywise below the matrix of ones `J`, whose left
  eigenvector `(1, 1)` has eigenvalue `2`, so every eigenvalue has real part at most `2`.
* A `1 × 1` matrix is irreducible.
* The rotation `!![0, -1; 1, 0]` is not Metzler, and it has no real eigenvalue with a nonzero
  real eigenvector, so the Metzler hypothesis is needed.
-/

open scoped Matrix
open MetaMathlibExt.Matrix

namespace MathlibExtTest.LinearAlgebra.Matrix.MetzlerWeakPerron

/-- The nilpotent `!![0, 0; 1, 0]` has spectral bound `0`, with the eigenvector `(0, 1)`. -/
example : ∃ (r : ℝ) (v : Fin 2 → ℝ), (∀ i, 0 ≤ v i) ∧ ∑ i, v i = 1 ∧
    !![(0 : ℝ), 0; 1, 0] *ᵥ v = r • v ∧ r = 0 ∧ v = ![0, 1] := by
  obtain ⟨r, v, hv, hsum, hWv, -⟩ := exists_nonneg_eigenvector_of_metzler
    (W := !![(0 : ℝ), 0; 1, 0]) (fun i j hij => by fin_cases i <;> fin_cases j <;> simp at hij ⊢)
  have h0 := congrFun hWv 0
  have h1 := congrFun hWv 1
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  rw [Fin.sum_univ_two] at hsum
  -- `0 = r v₀` and `v₀ = r v₁`
  have hr : r = 0 := by
    by_contra hr
    have hv0 : v 0 = 0 := by
      rcases h0 with h | h
      · exact absurd h hr
      · exact h
    rw [hv0] at h1
    have hv1 : v 1 = 0 := by
      rcases mul_eq_zero.1 h1.symm with h | h
      · exact absurd h hr
      · exact h
    rw [hv0, hv1] at hsum
    norm_num at hsum
  have hv0 : v 0 = 0 := by rw [hr, zero_mul] at h1; exact h1
  refine ⟨r, v, hv, by rw [Fin.sum_univ_two]; exact hsum, hWv, hr, ?_⟩
  funext i
  fin_cases i
  · simpa using hv0
  · simp
    linarith

/-- The triangular `!![1, 0; 1, 2]` has spectral bound `2`. -/
example : ∃ r, IsGreatest (Complex.re '' spectrum ℂ ((!![(1 : ℝ), 0; 1, 2]).map
    (algebraMap ℝ ℂ))) r ∧ r = 2 := by
  obtain ⟨r, v, hr, hv, hsum, hWv⟩ := isGreatest_re_spectrum_of_metzler
    (W := !![(1 : ℝ), 0; 1, 2]) (fun i j hij => by fin_cases i <;> fin_cases j <;> simp at hij ⊢)
  have h0 := congrFun hWv 0
  have h1 := congrFun hWv 1
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  rw [Fin.sum_univ_two] at hsum
  refine ⟨r, hr, ?_⟩
  by_cases hr1 : r = 1
  · -- then `v₀ + 2 v₁ = v₁`, so `v₀ + v₁ = 0`, against `v ≥ 0` and `v₀ + v₁ = 1`
    rw [hr1] at h1
    linarith [hv 0, hv 1]
  · have hv0 : v 0 = 0 := by
      have : (1 - r) * v 0 = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact absurd (by linarith : r = 1) hr1
      · exact h
    rw [hv0] at h1 hsum
    have hv1 : v 1 = 1 := by linarith
    rw [hv1] at h1
    linarith

/-- Below the matrix of ones, with left eigenvector `(1, 1)` and eigenvalue `2`, every eigenvalue
of `!![0, 0; 1, 0]` has real part at most `2`. -/
example (μ : ℂ) (hμ : μ ∈ spectrum ℂ ((!![(0 : ℝ), 0; 1, 0]).map (algebraMap ℝ ℂ))) :
    μ.re ≤ 2 := by
  refine re_le_of_mem_spectrum_of_le (V := fun _ _ => (1 : ℝ)) (u := fun _ => 1)
    (fun i j hij => by fin_cases i <;> fin_cases j <;> simp at hij ⊢)
    (fun i j => by fin_cases i <;> fin_cases j <;> simp) (fun _ => one_pos) ?_ hμ
  funext j
  simp [Matrix.vecMul, dotProduct]

/-- A matrix on one index is irreducible. -/
example : IsSupportIrreducible (!![(5 : ℝ)]) := IsSupportIrreducible.of_subsingleton _

/-- So is one over `ℤ`, and one on no index at all. -/
example : IsSupportIrreducible (!![(0 : ℤ)]) := IsSupportIrreducible.of_subsingleton _

example (A : Matrix (Fin 0) (Fin 0) ℝ) : IsSupportIrreducible A :=
  IsSupportIrreducible.of_subsingleton A

/-- The rotation `!![0, -1; 1, 0]` is not Metzler, and no real eigenvalue has a nonzero real
eigenvector. -/
example : ¬ (∀ i j : Fin 2, i ≠ j → 0 ≤ !![(0 : ℝ), -1; 1, 0] i j) ∧
    ∀ (r : ℝ) (v : Fin 2 → ℝ), !![(0 : ℝ), -1; 1, 0] *ᵥ v = r • v → v = 0 := by
  refine ⟨fun h => by have := h 0 1 (by decide); norm_num at this, fun r v hv => ?_⟩
  have h0 := congrFun hv 0
  have h1 := congrFun hv 1
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  -- `-v₁ = r v₀` and `v₀ = r v₁` give `v₀ (1 + r²) = 0`
  have hv0 : v 0 = 0 := by
    have : v 0 * (1 + r ^ 2) = 0 := by linear_combination h1 - r * h0
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · nlinarith [sq_nonneg r]
  have hv1 : v 1 = 0 := by rw [hv0] at h0; linarith
  funext i
  fin_cases i
  · simpa using hv0
  · simpa using hv1

end MathlibExtTest.LinearAlgebra.Matrix.MetzlerWeakPerron
