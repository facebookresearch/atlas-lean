/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.LinearCombination

/-!
# The determinant of a bordered matrix

For an `(n + 1) × (n + 1)` matrix `A` with leading `n × n` block `B`, last column `u` (above the
corner), last row `v` (left of the corner) and corner entry `d`,
`det A = d * det B - ∑ i j, v i * adj(B) i j * u j` (Cauchy's expansion along a border).

The proof expands `det A` along the last row; the cofactors used are those of the last row,
that is, the last column of the adjugate. Each non-corner minor is then expanded along its last
column, by a further expansion of `B` with one column replaced.

## Main results

* `Matrix.det_eq_corner_mul_det_sub_sum_adjugate`: the bordered determinant formula.
-/

@[expose] public section

open Matrix Finset Fin

namespace Matrix

/-- **Cauchy's bordered determinant formula.** Writing `B` for the leading `n × n` block of `A`,
`u i = A i (last n)` and `v i = A (last n) i`, we have
`det A = A (last n) (last n) * det B - ∑ i j, v i * adj(B) i j * u j`. -/
theorem det_eq_corner_mul_det_sub_sum_adjugate {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    let B : Matrix (Fin n) (Fin n) R := A.submatrix Fin.castSucc Fin.castSucc
    let u : Fin n → R := fun i => A i.castSucc (Fin.last n)
    let v : Fin n → R := fun i => A (Fin.last n) i.castSucc
    A.det =
      A (Fin.last n) (Fin.last n) * B.det -
        ∑ i : Fin n, ∑ j : Fin n, v i * B.adjugate i j * u j := by
  intro B u v
  have hexp := det_eq_sum_mul_adjugate_row A (Fin.last n)
  rw [hexp, Fin.sum_univ_castSucc]
  have hadj_last : adjugate A (Fin.last n) (Fin.last n) = B.det := by
    rw [adjugate_fin_succ_eq_det_submatrix]
    simp [succAbove_last, Fin.val_last, show n + n = 2 * n from (two_mul n).symm, pow_mul, B]
  rw [hadj_last]
  suffices h : ∑ j : Fin n,
      A (Fin.last n) (Fin.castSucc j) * adjugate A (Fin.castSucc j) (Fin.last n) =
    -(∑ i : Fin n, ∑ j : Fin n, v i * B.adjugate i j * u j) by
    rw [h]; ring
  have hkey : ∀ j : Fin n, adjugate A (Fin.castSucc j) (Fin.last n) =
      -(∑ i : Fin n, B.adjugate j i * u i) := by
    intro j
    rw [adjugate_fin_succ_eq_det_submatrix]
    simp only [succAbove_last, Fin.val_last, Fin.val_castSucc]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.succ_pred_eq_of_pos (Fin.pos j)).symm⟩
    have hsa_last : (Fin.castSucc j).succAbove (Fin.last m) = Fin.last (m + 1) := by
      rw [succAbove_castSucc_of_le j (Fin.last m) (Fin.le_last j)]
      rfl
    conv_lhs =>
      rw [show (m + 1 : ℕ) + ↑j = ↑j + (m + 1) from by ring]
      rw [show Fin.castSucc j = (Fin.castSucc j : Fin (m + 2)) from rfl]
    rw [det_succ_column (A.submatrix Fin.castSucc (Fin.castSucc j).succAbove) (Fin.last m)]
    simp only [Fin.val_last]
    simp only [submatrix_apply, hsa_last, succAbove_last]
    simp_rw [submatrix_submatrix]
    have hcol_comp :
        (Fin.castSucc j).succAbove ∘ (Fin.castSucc : Fin m → Fin (m + 1)) =
        Fin.castSucc ∘ j.succAbove := by
      ext c
      simp [castSucc_succAbove_castSucc]
    simp_rw [hcol_comp]
    change _ = -(∑ i, (A.submatrix Fin.castSucc Fin.castSucc).adjugate j i *
      A (Fin.castSucc i) (Fin.last (m + 1)))
    simp_rw [adjugate_fin_succ_eq_det_submatrix (A.submatrix Fin.castSucc Fin.castSucc),
             submatrix_submatrix]
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    congr 1; ext i
    have key : ((-1 : R) ^ (↑j + (m + 1))) * ((-1 : R) ^ (↑i + m)) =
        -((-1 : R) ^ ((↑i : ℕ) + ↑j)) := by
      rw [← pow_add]
      have hexp : (↑j : ℕ) + (m + 1) + (↑i + m) = (↑i + ↑j) + (2 * m + 1) := by omega
      rw [hexp, pow_add, show ((-1 : R) ^ (2 * m + 1)) = -1 from by
        rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]]
      ring
    linear_combination key * A (Fin.castSucc i) (Fin.last (m + 1)) *
      (A.submatrix (Fin.castSucc ∘ i.succAbove) (Fin.castSucc ∘ j.succAbove)).det
  simp_rw [hkey, mul_neg, Finset.sum_neg_distrib, neg_inj, Finset.mul_sum]
  congr 1; ext j; congr 1; ext i
  ring

end Matrix
