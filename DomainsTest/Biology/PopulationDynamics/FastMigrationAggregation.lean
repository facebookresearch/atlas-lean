/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.PopulationDynamics.FastMigrationAggregation
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Patch totals, projection order, and the periodic two-patch boundary -/

@[expose] public section

open Domains.Biology.FastMigration Matrix

example : (classTotals (Fin 2) (Fin 2) *ᵥ
    (fun p => (![![2, 3], ![5, 7]] : Fin 2 → Fin 2 → ℝ) p.1 p.2)) 1 = 10 := by
  rw [classTotals_mulVec]
  norm_num [Fin.sum_univ_two]

example : (patchAllocation (fun _ : Fin 1 => (![1 / 4, 3 / 4] : Fin 2 → ℝ)) *
    classTotals (Fin 2) (Fin 1)) (1, 0) (0, 0) = 3 / 4 := by
  rw [allocation_mul_totals]
  norm_num [blockDiagonal_apply, vecMulVec_apply]

example : let d : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![!![1, 4; 3, 2], !![0, 8; 2, 1]]
    let v : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![1 / 4, 3 / 4]]
    (classTotals (Fin 2) (Fin 2) * (blockDiagonal d).submatrix Prod.swap Prod.swap *
      patchAllocation v) 0 1 = 7 := by
  dsimp only
  rw [reduced_demography_apply]
  norm_num [Fin.sum_univ_two]

private def swap : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

private theorem swap_sq : swap ^ 2 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [pow_two, swap, Matrix.mul_apply, Fin.sum_univ_two]

example (n : ℕ) : swap ^ (2 * n) = 1 ∧ swap ^ (2 * n + 1) = swap := by
  have he : swap ^ (2 * n) = 1 := by rw [pow_mul, swap_sq, one_pow]
  exact ⟨he, by rw [pow_succ, he, one_mul]⟩
