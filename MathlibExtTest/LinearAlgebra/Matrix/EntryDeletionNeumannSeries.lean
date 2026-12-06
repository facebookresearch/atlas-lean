/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.EntryDeletionNeumannSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Tests for entry deletion along a labelling and the Neumann series of entry-deleted
nonnegative matrices. Direct unfolding checks of `deleteEntries` with three labellings of the
entries of a `2 × 2` matrix (edge labels `(j, i)`, entry labels `(i, j)`, row labels `i`) show
which entry each label deletes; the `L∞` norm of a matrix whose largest row sum (`3 / 4`)
differs from its largest column sum (`1 / 2`) is bounded by `3 / 4` and not by `5 / 8`; and the
supermodularity theorem applies to a matrix with row sums `3 / 4`. -/

@[expose] public section

open Matrix MetaMathlibExt.SetFunction
open scoped Matrix.Norms.Operator

namespace MathlibExtTest.LinearAlgebra.Matrix.EntryDeletionNeumannSeries

-- Edge labels `(j, i)`: deleting the label `(0, 1)` removes the entry in row `1`, column `0`.
example : (!![1, 2; 3, 4] : Matrix (Fin 2) (Fin 2) ℝ).deleteEntries (fun i j => (j, i))
    {((0 : Fin 2), (1 : Fin 2))} = !![1, 2; 0, 4] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [deleteEntries]

example : (!![1, 2; 3, 4] : Matrix (Fin 2) (Fin 2) ℝ).deleteEntries (fun i j => (j, i))
    {((0 : Fin 2), (1 : Fin 2))} ≠ !![1, 0; 3, 4] := by
  intro h
  have := congrFun (congrFun h 1) 0
  simp [deleteEntries] at this

-- Entry labels `(i, j)`: the same label removes the entry in row `0`, column `1`.
example : (!![1, 2; 3, 4] : Matrix (Fin 2) (Fin 2) ℝ).deleteEntries (fun i j => (i, j))
    {((0 : Fin 2), (1 : Fin 2))} = !![1, 0; 3, 4] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [deleteEntries]

-- Row labels: several entries share a label, and deleting it clears the whole row.
example : (!![1, 2; 3, 4] : Matrix (Fin 2) (Fin 2) ℝ).deleteEntries (fun i _ => i)
    {(1 : Fin 2)} = !![1, 2; 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [deleteEntries]

-- Row scaling commutes with deletion on a concrete instance.
example : diagonal ![2, 3] * (!![1, 2; 3, 4] : Matrix (Fin 2) (Fin 2) ℝ).deleteEntries
    (fun i j => (j, i)) {((0 : Fin 2), (1 : Fin 2))} = !![2, 4; 0, 12] := by
  rw [diagonal_mul_deleteEntries]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [deleteEntries, diagonal_mul]

-- Largest row sum `3 / 4`, largest column sum `1 / 2`.
example : ‖(!![1 / 2, 1 / 4; 0, 1 / 8] : Matrix (Fin 2) (Fin 2) ℝ)‖ ≤ 3 / 4 := by
  rw [linfty_opNorm_le_iff_of_nonneg (fun i j => by fin_cases i <;> fin_cases j <;> norm_num)
    (by norm_num)]
  intro i
  fin_cases i <;> norm_num [Fin.sum_univ_two]

example : ¬ ‖(!![1 / 2, 1 / 4; 0, 1 / 8] : Matrix (Fin 2) (Fin 2) ℝ)‖ ≤ 5 / 8 := by
  rw [linfty_opNorm_le_iff_of_nonneg (fun i j => by fin_cases i <;> fin_cases j <;> norm_num)
    (by norm_num)]
  intro h
  have := h 0
  norm_num [Fin.sum_univ_two] at this

-- The supermodularity theorem for `A = 1 / 4 • 1` and the swap matrix `C` scaled by `1 / 2`.
example (Q : Set (Fin 2 × Fin 2)) :
    Antitone (fun P => ((1 - (!![1 / 4, 0; 0, 1 / 4] +
      (!![0, 1 / 2; 1 / 2, 0] : Matrix (Fin 2) (Fin 2) ℝ).deleteEntries (fun i j => (i, j)) P))⁻¹ :
        Matrix (Fin 2) (Fin 2) ℝ) 0 1) ∧
    IsSupermodularOn (fun P => ((1 - (!![1 / 4, 0; 0, 1 / 4] +
      (!![0, 1 / 2; 1 / 2, 0] : Matrix (Fin 2) (Fin 2) ℝ).deleteEntries (fun i j => (i, j)) P))⁻¹ :
        Matrix (Fin 2) (Fin 2) ℝ) 0 1) Q := by
  have hs : Summable fun k : ℕ =>
      ((!![1 / 4, 0; 0, 1 / 4] + !![0, 1 / 2; 1 / 2, 0] : Matrix (Fin 2) (Fin 2) ℝ)) ^ k := by
    refine summable_geometric_of_norm_lt_one (lt_of_le_of_lt (b := 3 / 4) ?_ (by norm_num))
    rw [linfty_opNorm_le_iff_of_nonneg (fun i j => by fin_cases i <;> fin_cases j <;> norm_num)
      (by norm_num)]
    intro i
    fin_cases i <;> norm_num [Fin.sum_univ_two]
  have := inv_one_sub_add_deleteEntries
    (fun i j => by fin_cases i <;> fin_cases j <;> norm_num)
    (fun i j => by fin_cases i <;> fin_cases j <;> norm_num) (fun i j => (i, j)) hs 0 1 Q
  exact ⟨this.2.2.1, this.2.2.2⟩

end MathlibExtTest.LinearAlgebra.Matrix.EntryDeletionNeumannSeries
