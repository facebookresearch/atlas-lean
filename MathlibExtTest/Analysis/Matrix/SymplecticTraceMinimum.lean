/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Matrix.SymplecticTraceMinimum

open Matrix Finset

namespace SymplecticTraceMinimumTest

private abbrev V := Fin 2 ⊕ Fin 2
private abbrev W := Fin 1 ⊕ Fin 1
private noncomputable def A : Matrix V V ℝ := diagonal (Sum.elim ![1 / 2, 5] ![8, 5])
private noncomputable def S : Matrix V V ℝ := diagonal (Sum.elim ![2, 1] ![1 / 2, 1])

-- The first ordinary diagonal entries are not the symplectic eigenvalues. The change of
-- coordinates scales one member of a symplectic pair by two and the other by one half.
private lemma sympl : S ∈ symplecticGroup (Fin 2) ℝ := by
  rw [SymplecticGroup.mem_iff', S, ← fromBlocks_diagonal]
  simp only [fromBlocks_transpose, J, fromBlocks_multiply]
  simp only [transpose_zero, diagonal_transpose, Matrix.mul_zero, Matrix.zero_mul, add_zero,
    zero_add, Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul, diagonal_mul_diagonal]
  congr 1 <;> ext i j <;> fin_cases i <;> fin_cases j <;> norm_num [one_apply, diagonal_apply]

private lemma spec : Sᵀ * A * S = diagonal (Sum.elim ![2, 5] ![2, 5]) := by
  simp only [S, A, diagonal_transpose, diagonal_mul_diagonal]
  congr 1
  funext i
  rcases i with i | i <;> fin_cases i <;> norm_num

private lemma pos : A.PosDef := by
  apply posDef_diagonal_iff.mpr
  rintro (i | i) <;> fin_cases i <;> norm_num

private lemma ordered : Monotone (![2, 5] : Fin 2 → ℝ) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> norm_num at *

-- A rectangular minimum is 4 rather than the ordinary sum of the two smallest diagonal
-- entries (1/2 and 5). The specified minimizing columns have squared lengths 4 and 1/4.
example :
    let M := S.submatrix id (Sum.map (Fin.castLE (by decide : 1 ≤ 2)) (Fin.castLE (by decide : 1 ≤ 2)))
    IsLeast {r : ℝ | ∃ X : Matrix V W ℝ,
      Xᵀ * J (Fin 2) ℝ * X = J (Fin 1) ℝ ∧ (Xᵀ * A * X).trace = r} 4 ∧
    (Mᵀ * A * M).trace = 4 ∧ (Mᵀ * M) (.inl 0) (.inl 0) = 4 ∧
    (Mᵀ * M) (.inr 0) (.inr 0) = 1 / 4 := by
  intro M
  have h := pos.isLeast_trace_of_symplectic_diagonalization (le_refl 1) (by decide : 1 ≤ 2)
    ⟨S, sympl⟩ ![2, 5] ordered spec
  have cost : 2 * ∑ i : Fin 1, (![2, 5] : Fin 2 → ℝ) (i.castLE (by decide)) = 4 := by
    norm_num [Fin.sum_univ_one]
  rw [cost] at h
  refine ⟨h.2, h.1.2, ?_, ?_⟩ <;>
    norm_num [M, S, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, submatrix_apply,
      transpose_apply, diagonal_apply, Fin.ext_iff]

-- Full frame with a repeated Williamson entry: both copies contribute at each index.
example (c : ℝ) (hc : 0 < c) :
    IsLeast {r : ℝ | ∃ X : Matrix V V ℝ, Xᵀ * J (Fin 2) ℝ * X = J (Fin 2) ℝ ∧
      (Xᵀ * diagonal (fun _ : V ↦ c) * X).trace = r} (4 * c) := by
  have hp : (diagonal (fun _ : V ↦ c)).PosDef := posDef_diagonal_iff.mpr fun _ ↦ hc
  have h := hp.isLeast_trace_of_symplectic_diagonalization (by decide : 1 ≤ 2) (le_refl 2)
    1 (fun _ ↦ c) monotone_const (by simp)
  have hcost : (2 : ℝ) * ∑ _ : Fin 2, c = 4 * c := by simp; ring
  simpa only [hcost] using h.2

end SymplecticTraceMinimumTest
