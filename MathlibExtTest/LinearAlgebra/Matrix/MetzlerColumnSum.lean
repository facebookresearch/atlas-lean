/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.MetzlerColumnSum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Tests for `MathlibExt.LinearAlgebra.Matrix.MetzlerColumnSum`

The column-sum bound on concrete `2 × 2` matrices: a Metzler matrix with negative column sums is
Hurwitz and injective, the bound is attained, and each hypothesis is needed (a Metzler matrix with
a positive column sum, a non-Metzler matrix with negative column sums, and a Metzler matrix with
zero column sums fail the conclusions).
-/

@[expose] public section

open Matrix MetaMathlibExt.Matrix

namespace MathlibExtTest.LinearAlgebra.Matrix.MetzlerColumnSum

/-- **Eigenvalues of a real `2 × 2` matrix from its characteristic determinant.** If a real
`2 × 2` matrix `A` and a real number `c` satisfy `(c - A 0 0) * (c - A 1 1) - A 0 1 * A 1 0 = 0`,
then `c` is a complex eigenvalue of `A`.

Source: test helper, from `det (c - A) = 0` (Mathlib's `Matrix.det_fin_two`). -/
theorem mem_spectrum_of_det {A : Matrix (Fin 2) (Fin 2) ℝ} {c : ℝ}
    (h : (c - A 0 0) * (c - A 1 1) - A 0 1 * A 1 0 = 0) :
    (c : ℂ) ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)) := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.algebraMap_matrix_apply, Matrix.map_apply,
    Complex.coe_algebraMap, Algebra.algebraMap_self, RingHom.id_apply]
  simp only [Fin.isValue, ite_true, one_ne_zero, zero_ne_one, ite_false, zero_sub, neg_mul_neg]
  exact_mod_cast h

-- Columns `-1` and `-2`, off-diagonal entries `1`: Hurwitz.
example : (!![-2, 1; 1, -3] : Matrix (Fin 2) (Fin 2) ℝ).IsHurwitz :=
  isHurwitz_of_colSum_neg (fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all)
    (fun k => by fin_cases k <;> norm_num [Fin.sum_univ_two])

-- The same matrix is injective on vectors.
example (v w : Fin 2 → ℝ) (h : !![-2, 1; 1, -3] *ᵥ v = !![-2, 1; 1, -3] *ᵥ w) : v = w :=
  mulVec_injective_of_colSum_neg (A := !![-2, 1; 1, -3])
    (fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all)
    (fun k => by fin_cases k <;> norm_num [Fin.sum_univ_two]) h

-- The bound is attained: both columns of `!![-1, 1; 0, -2]` add up to `-1`, an eigenvalue.
example : ∃ k, ((-1 : ℝ) : ℂ).re ≤ ∑ i, (!![-1, 1; 0, -2] : Matrix (Fin 2) (Fin 2) ℝ) i k ∧
    ∀ k, ∑ i, (!![-1, 1; 0, -2] : Matrix (Fin 2) (Fin 2) ℝ) i k = -1 := by
  obtain ⟨k, hk⟩ := exists_re_le_colSum_of_mem_spectrum (A := !![-1, 1; 0, -2])
    (fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all)
    (mem_spectrum_of_det (c := -1) (by norm_num))
  exact ⟨k, hk, fun k => by fin_cases k <;> norm_num [Fin.sum_univ_two]⟩

-- A positive column sum: the Metzler matrix `!![0, 1; 1, 0]` has eigenvalue `1`.
example : ¬ (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ).IsHurwitz := fun h => by
  have := h _ (mem_spectrum_of_det (A := !![0, 1; 1, 0]) (c := 1) (by norm_num))
  norm_num at this

-- Not Metzler: `!![1, -3; -3, 1]` has column sums `-2` but eigenvalue `4`.
example : ¬ (!![1, -3; -3, 1] : Matrix (Fin 2) (Fin 2) ℝ).IsHurwitz := fun h => by
  have := h _ (mem_spectrum_of_det (A := !![1, -3; -3, 1]) (c := 4) (by norm_num))
  norm_num at this

-- Zero column sums: `!![-1, 1; 1, -1]` sends `(1, 1)` and `0` to `0`.
example : ¬ Function.Injective (!![-1, 1; 1, -1] : Matrix (Fin 2) (Fin 2) ℝ).mulVec := fun h => by
  have h1 := @h ![1, 1] 0 (by
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two])
  have := congrFun h1 0
  norm_num at this

end MathlibExtTest.LinearAlgebra.Matrix.MetzlerColumnSum
