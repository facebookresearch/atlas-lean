/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.MMatrix
import Mathlib.Analysis.Matrix.Normed

/-! Tests for Hurwitz matrices and nonsingular M-matrices: positive scalar matrices are
nonsingular M-matrices (non-vacuity witness), their inverses are nonnegative, a matrix with a
positive off-diagonal entry is not a Z-matrix, the Neumann series of `(1 / 2) • 1` and of a
nilpotent matrix of norm `2`, and the Collatz–Wielandt bound for a permutation matrix. -/

open Matrix

namespace MathlibExtTest.LinearAlgebra.Matrix.MMatrix

/-- The complexification of the real scalar matrix `c • 1` is the complex scalar `c`. -/
example (c : ℝ) :
    (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)).map (algebraMap ℝ ℂ) =
      algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) (c : ℂ) :=
  map_smul_one_algebraMap c

/-- The spectrum of the real scalar matrix `c • 1` is `{c}`. -/
example (c : ℝ) :
    spectrum ℂ ((c • (1 : Matrix (Fin 2) (Fin 2) ℝ)).map (algebraMap ℝ ℂ)) = {(c : ℂ)} :=
  spectrum_smul_one c

/-- A negative scalar matrix is Hurwitz. -/
example {c : ℝ} (hc : c < 0) : (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)).IsHurwitz :=
  isHurwitz_smul_one hc

/-- Boundary: over the empty index type every scalar matrix is Hurwitz (no eigenvalues), so
`isHurwitz_smul_one` needs no `Nonempty` hypothesis. -/
example : ((-1 : ℝ) • (1 : Matrix (Fin 0) (Fin 0) ℝ)).IsHurwitz :=
  isHurwitz_smul_one (by norm_num)

/-- **Non-vacuity witness.** For `c > 0`, `c • 1` is a nonsingular M-matrix. -/
example {c : ℝ} (hc : 0 < c) : (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)).IsNonsingularMMatrix :=
  isNonsingularMMatrix_smul_one hc

/-- Its inverse is entrywise nonnegative, and it is invertible. -/
example : IsUnit ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
    ∀ i j, 0 ≤ ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ i j :=
  ⟨(isNonsingularMMatrix_smul_one two_pos).isUnit,
    (isNonsingularMMatrix_smul_one two_pos).inv_nonneg⟩

/-- A matrix with a positive off-diagonal entry is not a Z-matrix. -/
example : ¬ (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ).IsZMatrix := by
  intro h
  have := h 0 1 (by decide)
  norm_num at this

/-- `0` has spectral radius `0 < 1`, so `(1 - 0)⁻¹ = 1` is nonnegative. -/
example (i j : Fin 2) : 0 ≤ (1 - (0 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ i j := by
  refine inv_one_sub_nonneg (K := 0) (fun _ _ => le_rfl) ?_ i j
  rw [Matrix.map_zero _ (map_zero _), spectralRadius, quasispectrum_eq_spectrum_union_zero,
    spectrum.zero_eq]
  simp

/-- **Neumann series.** `(1 / 2) • 1` has spectral radius `1 / 2 < 1`, so `∑ n, ((1 / 2) • 1)ⁿ`
converges to `(1 - (1 / 2) • 1)⁻¹ = 2 • 1`. -/
example : HasSum (fun n : ℕ => ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ n)
    ((2 : ℝ) • 1) := by
  have hρ : spectralRadius ℂ (((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).map
      (algebraMap ℝ ℂ)) < 1 := by
    rw [spectralRadius, quasispectrum_eq_spectrum_union_zero, spectrum_smul_one, iSup_union,
      iSup_singleton, iSup_singleton, nnNorm_zero, ENNReal.coe_zero, max_eq_left zero_le]
    have : ‖((1 / 2 : ℝ) : ℂ)‖₊ = 1 / 2 := by
      ext
      simp
    rw [this]
    norm_num
  have hinv : (1 - (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ = (2 : ℝ) • 1 := by
    refine inv_eq_right_inv ?_
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.one_mul, smul_smul]
    norm_num [two_smul]
  rw [← hinv]
  exact hasSum_pow_of_spectralRadius_lt_one hρ

/-- The nilpotent matrix `!![0, 2; 0, 0]` has spectral radius `0`: its only complex eigenvalue
is `0`. -/
private theorem spectralRadius_nilpotent :
    spectralRadius ℂ ((!![0, 2; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ).map (algebraMap ℝ ℂ)) = 0 := by
  have hspec : ∀ x ∈ spectrum ℂ ((!![0, 2; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ).map
      (algebraMap ℝ ℂ)), x = 0 := by
    intro x hx
    by_contra h0
    apply hx
    have hx2 : algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) x -
        (!![0, 2; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ).map (algebraMap ℝ ℂ) = !![x, -2; 0, x] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [algebraMap_matrix_apply]
    rw [spectrum.mem_resolventSet_iff, hx2, isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
      det_fin_two_of]
    simpa using h0
  refine le_antisymm (iSup₂_le fun k hk => ?_) zero_le
  rw [quasispectrum_eq_spectrum_union_zero] at hk
  rcases hk with hk | hk
  · simp [hspec k hk]
  · simp [Set.mem_singleton_iff.1 hk]

open scoped Matrix.Norms.Operator in
/-- **Spectral radius, not norm.** `K = !![0, 2; 0, 0]` has spectral radius `0 < 1`, so its
Neumann series converges, to `(1 - K)⁻¹ = 1 + K`, although `‖K‖ ≥ 2` in the induced infinity
operator norm (the maximum absolute row sum): the geometric-series results that need `‖K‖ < 1`
do not apply to it in that norm. -/
example : HasSum (fun n : ℕ => (!![0, 2; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) ^ n)
      (1 + !![0, 2; 0, 0]) ∧
    2 ≤ ‖(!![0, 2; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ)‖ := by
  have hinv : (1 - (!![0, 2; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ = 1 + !![0, 2; 0, 0] := by
    refine inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  have hnorm := Matrix.norm_apply_le_linfty_opNorm (!![0, 2; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) 0 1
  refine ⟨?_, by simpa using hnorm⟩
  rw [← hinv]
  exact hasSum_pow_of_spectralRadius_lt_one (by rw [spectralRadius_nilpotent]; exact zero_lt_one)

/-- **Collatz–Wielandt.** The swap matrix fixes `(1, 1)`, so its spectral radius is `≥ 1`. -/
example : ENNReal.ofReal 1 ≤
    spectralRadius ℂ ((!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ).map (algebraMap ℝ ℂ)) := by
  refine le_spectralRadius_of_smul_le_mulVec (z := fun _ => 1) ?_ (fun _ => zero_le_one) ?_
    zero_le_one ?_
  · intro i j; fin_cases i <;> fin_cases j <;> simp
  · intro h; simpa using congr_fun h 0
  · intro i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

end MathlibExtTest.LinearAlgebra.Matrix.MMatrix
