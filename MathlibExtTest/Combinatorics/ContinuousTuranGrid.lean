/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.ContinuousTuranGrid
import Mathlib.Tactic.NormNum

open MetaMathlibExt

-- The lower estimate applies already at the minimum row count.
example :
    (fun n : ℕ => (n : ℝ) ^ (5 / 3 : ℝ)) =O[Filter.atTop]
      (fun n : ℕ => opx n (({-3, 0, 4} : Set ℝ) ×ˢ ({0, 1, 7} : Set ℝ))) := by
  simpa using (opx_grid_three_columns_isTheta
    (X := {-3, 0, 4}) (Y := {0, 1, 7}) (by norm_num) (by norm_num)).2

-- Adding a fourth, irregularly spaced row still gives the same upper exponent.
example :
    (fun n : ℕ => opx n (({-3, 0, 4} : Set ℝ) ×ˢ ({0, 1, 7, 9} : Set ℝ))) =O[Filter.atTop]
      (fun n : ℕ => (n : ℝ) ^ (5 / 3 : ℝ)) := by
  simpa using (opx_grid_three_columns_isTheta
    (X := {-3, 0, 4}) (Y := {0, 1, 7, 9}) (by norm_num) (by norm_num)).1

open MeasureTheory Set

-- In one dimension the entire region is the interval (0, 3), not just the witness box.
example :
    ENNReal.ofReal (((3 : ℝ) / (1 : ℕ) - 1) ^ (1 : ℕ)) = 2 ∧
    volume {y : Fin 1 → ℝ | (∀ i : Fin 1, y i < 3 - (i : ℕ) * 1) ∧
      (∀ i : Fin 1, (i : ℕ) + 1 = 1 → 0 < y i) ∧
      ∀ i j : Fin 1, (j : ℕ) = (i : ℕ) + 1 → y j + 1 < y i} = 3 := by
  constructor
  · norm_num
  · have hregion : {y : Fin 1 → ℝ | (∀ i : Fin 1, y i < 3 - (i : ℕ) * 1) ∧
        (∀ i : Fin 1, (i : ℕ) + 1 = 1 → 0 < y i) ∧
        ∀ i j : Fin 1, (j : ℕ) = (i : ℕ) + 1 → y j + 1 < y i} =
        univ.pi (fun _ : Fin 1 => Ioo (0 : ℝ) 3) := by
      ext y
      simp [Fin.forall_fin_succ, and_comm]
    rw [hregion, Real.volume_pi_Ioo]
    norm_num

-- No coordinates impose constraints in dimension zero; even at n = 0 the volume is one.
example :
    ENNReal.ofReal (((0 : ℝ) / (0 : ℕ) - 2) ^ (0 : ℕ)) = 1 ∧
    volume {y : Fin 0 → ℝ | (∀ i : Fin 0, y i < 0 - (i : ℕ) * 2) ∧
      (∀ i : Fin 0, (i : ℕ) + 1 = 0 → 0 < y i) ∧
      ∀ i j : Fin 0, (j : ℕ) = (i : ℕ) + 1 → y j + 2 < y i} = 1 := by
  constructor
  · norm_num
  · have hregion : {y : Fin 0 → ℝ | (∀ i : Fin 0, y i < 0 - (i : ℕ) * 2) ∧
        (∀ i : Fin 0, (i : ℕ) + 1 = 0 → 0 < y i) ∧
        ∀ i j : Fin 0, (j : ℕ) = (i : ℕ) + 1 → y j + 2 < y i} =
        univ.pi (fun _ : Fin 0 => Ioo (0 : ℝ) 0) := by
      ext y
      simp
    rw [hregion, Real.volume_pi_Ioo]
    simp

-- The public estimate applies with two coordinates and a positive gap.
example : (1 : ENNReal) ≤
    volume {y : Fin 2 → ℝ | (∀ i : Fin 2, y i < 4 - (i : ℕ) * 1) ∧
      (∀ i : Fin 2, (i : ℕ) + 1 = 2 → 0 < y i) ∧
      ∀ i j : Fin 2, (j : ℕ) = (i : ℕ) + 1 → y j + 1 < y i} := by
  convert volume_staircase_simplex_ge (t := 2) (c := 1) (n := 4) (by norm_num) (by norm_num) using 1
  norm_num
