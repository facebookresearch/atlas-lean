/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.RowBlockMoorePenrose
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Examples for the Moore–Penrose inverse of a row stack

We compute reference inverses from the four Penrose equations, independently of the splitting
criterion. The sum indexing the rows of a stack has the first block on the left.
-/

namespace MathlibExtTest.RowBlockMoorePenrose

open Matrix

private abbrev row (a b : ℝ) : Matrix (Fin 1) (Fin 2) ℝ := of fun _ ↦ ![a, b]
private abbrev col (a b : ℝ) : Matrix (Fin 2) (Fin 1) ℝ := (row a b)ᵀ
private abbrev rows₃ (n : ℕ) (a b c : ℝ) : Matrix (Fin n) (Fin 3) ℝ := of fun _ ↦ ![a, b, c]

-- Evaluate a small matrix equality entry by entry, including sums over a block index.
local macro "entries" : tactic => `(tactic|
  (ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [row, col, rows₃, Function.swap, Matrix.mul_apply, Matrix.transpose_apply,
      Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_three, Matrix.one_apply]))

local macro "penrose" : tactic => `(tactic|
  (apply Eq.symm
   apply Matrix.IsMoorePenroseInverse.eq_moorePenrose
   exact ⟨by entries, by entries, by entries, by entries⟩))

private lemma row10_inv : (row 1 0).moorePenrose = col 1 0 := by penrose
private lemma row01_inv : (row 0 1).moorePenrose = col 0 1 := by penrose
private lemma row11_inv : (row 1 1).moorePenrose = col (1 / 2) (1 / 2) := by penrose

-- Repeating a row gives two half-columns, not two full columns.
private lemma repeated_inv : (fromRows (row 1 0) (row 1 0)).moorePenrose =
    fromCols (col (1 / 2) 0) (col (1 / 2) 0) := by penrose

private lemma repeated_not_split : (fromRows (row 1 0) (row 1 0)).moorePenrose ≠
    fromCols (row 1 0).moorePenrose (row 1 0).moorePenrose := by
  rw [repeated_inv, row10_inv]
  intro h
  have he := congrArg (fun M ↦ M 0 (Sum.inr 0)) h
  norm_num [col, row, Function.swap] at he

example : let A := row 1 0
    let R := fromRows A A
    let S := fromCols A.moorePenrose A.moorePenrose
    R * S * R = (2 : ℝ) • R ∧ R * S * R ≠ R := by
  dsimp only
  refine ⟨?_, fun h ↦ repeated_not_split ((RowBlock.split_iff _ _).1.mpr h)⟩
  rw [row10_inv]
  entries

-- The triangular stack is regular but its individual row inverses still do not concatenate.
private lemma triangular_inv : (fromRows (row 1 0) (row 1 1)).moorePenrose =
    fromCols (col 1 (-1)) (col 0 1) := by penrose

example : let R := fromRows (row 1 0) (row 1 1)
    R * R.moorePenrose = 1 ∧ R.moorePenrose * R = 1 := by
  dsimp only
  rw [triangular_inv]
  exact ⟨by entries, by entries⟩

example : (fromRows (row 1 0) (row 1 1)).moorePenrose ≠
    fromCols (row 1 0).moorePenrose (row 1 1).moorePenrose := by
  intro h
  obtain ⟨hi, hc, _⟩ := RowBlock.split_iff (row 1 0) (row 1 1)
  have he := congrArg (fun M ↦ M 0 0) (hc.mp (hi.mp h))
  norm_num [row, Matrix.mul_apply, Matrix.transpose_apply, Function.swap, Fin.sum_univ_two] at he

-- Removing the first coordinate from [1,1] leaves the nonzero residual [0,1].
private noncomputable abbrev residual := row 1 1 * (1 - (row 1 0).moorePenrose * row 1 0)

private lemma residual_eq : residual = row 0 1 := by
  rw [residual, row10_inv]
  entries

private lemma axes_inv : (fromRows (row 1 0) (row 0 1)).moorePenrose =
    fromCols (col 1 0) (col 0 1) := by penrose

-- All three conclusions of the residual theorem, with the new inverse evaluated explicitly.
example : row 1 1 - (row 1 1 * (row 1 0).moorePenrose) * row 1 0 = row 0 1 ∧
    row 1 0 * (row 0 1)ᵀ = 0 ∧
    (fromRows (row 1 0) residual).moorePenrose = fromCols (col 1 0) (col 0 1) := by
  obtain ⟨he, hz, hs⟩ := RowBlock.orthogonalized_split (row 1 0) (row 1 1)
  refine ⟨he.symm.trans residual_eq, ?_, ?_⟩
  · rwa [← residual_eq]
  · exact hs.trans (by rw [show row 1 1 * _ = row 0 1 from residual_eq, row10_inv, row01_inv])

example : let R' := fromRows (row 1 0) residual
    R' * R'.moorePenrose = 1 ∧ R'.moorePenrose * R' = 1 := by
  dsimp only
  rw [residual_eq, axes_inv]
  exact ⟨by entries, by entries⟩

-- The old second column [1/2,1/2] fails even the first equation for the corrected stack.
private lemma old_split_not_inner : let R' := fromRows (row 1 0) residual
    let S := fromCols (row 1 0).moorePenrose (row 1 1).moorePenrose
    R' * S * R' ≠ R' := by
  dsimp only
  rw [residual_eq, row10_inv, row11_inv]
  intro h
  have he := congrArg (fun M ↦ M (Sum.inl 0) 1) h
  norm_num [row, col, Function.swap, Matrix.mul_apply, Fin.sum_univ_two, Fintype.sum_sum_type] at he

-- A nonzero rank-one 2 × 3 block with repeated rows, orthogonal to a nonzero row.
private abbrev repeated := rows₃ 2 1 0 0
private abbrev perpendicular := rows₃ 1 0 1 0

example : repeated.rank = 1 := by
  apply le_antisymm
  · have h : repeated = vecMulVec (fun _ ↦ 1) ![1, 0, 0] := by
      ext i j
      simp [repeated, rows₃, vecMulVec]
    rw [h]
    exact rank_vecMulVec_le _ _
  · let f : Fin 1 → Fin 2 := fun _ ↦ 0
    let g : Fin 1 → Fin 3 := fun _ ↦ 0
    have h : repeated.submatrix f g = 1 := by
      dsimp only [f, g]
      entries
    simpa [h] using repeated.rank_submatrix_le f g

private lemma repeated_rect_inv : repeated.moorePenrose = (rows₃ 2 (1 / 2) 0 0)ᵀ := by penrose
private lemma perpendicular_inv : perpendicular.moorePenrose = perpendicularᵀ := by penrose

private lemma rectangular_inv : (fromRows repeated perpendicular).moorePenrose =
    fromCols (rows₃ 2 (1 / 2) 0 0)ᵀ perpendicularᵀ := by penrose

-- In both directions, start with independently checked concrete inputs to the criterion.
example : LinearMap.range perpendicularᵀ.mulVecLin ≤ LinearMap.ker repeated.mulVecLin := by
  obtain ⟨hi, hc, hr⟩ := RowBlock.split_iff repeated perpendicular
  apply hr.mp ∘ hc.mp ∘ hi.mp
  rw [rectangular_inv, repeated_rect_inv, perpendicular_inv]

example : (fromRows repeated perpendicular).moorePenrose =
    fromCols repeated.moorePenrose perpendicular.moorePenrose := by
  have hz : repeated * perpendicularᵀ = 0 := by entries
  have hr : LinearMap.range perpendicularᵀ.mulVecLin ≤ LinearMap.ker repeated.mulVecLin := by
    rw [LinearMap.range_le_ker_iff, ← Matrix.mulVecLin_mul, hz, Matrix.mulVecLin_zero]
  obtain ⟨hi, hc, hr'⟩ := RowBlock.split_iff repeated perpendicular
  exact hi.mpr (hc.mpr (hr'.mpr hr))

-- With no rows in the first block, the nontrivial inverse of the other block survives unchanged.
example : let A : Matrix (Fin 0) (Fin 2) ℝ := 0
    (fromRows A (row 1 1)).moorePenrose = fromCols 0 (col (1 / 2) (1 / 2)) := by
  intro A
  obtain ⟨hi, hc, _⟩ := RowBlock.split_iff A (row 1 1)
  have hs := hi.mpr (hc.mpr (by simp [A]))
  simpa only [A, moorePenrose_zero, row11_inv] using hs

end MathlibExtTest.RowBlockMoorePenrose
