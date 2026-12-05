/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.KuniskyKomlosLowerBound
import Mathlib.LinearAlgebra.Matrix.Notation

open scoped ENNReal
open MatrixDiscrepancy KomlosDiscrepancyWanted

namespace MathlibExtTest.KuniskyKomlosLowerBound

example : kunisky2023LowerBound := kunisky2023LowerBound_holds

-- The empty sum at `k = 0` leaves the exact bound 1 in dimension one.
example :
    ENNReal.ofReal
      ((2 : ℝ) ^ (-(0 : ℝ) / 2) + ∑ a ∈ Finset.Icc (1 : ℕ) 0, (2 : ℝ) ^ (-(a : ℝ) / 2)) =
      dimensionConstant (2 ^ 0) := by
  norm_num [dimensionConstant_one]

private noncomputable def firstHaar : Matrix (Fin 2) (Fin 2) ℝ :=
  (Real.sqrt 2 / 2) • !![1, 1; 1, -1]

private theorem firstHaar_admissible : ColumnAdmissible firstHaar := by
  apply (columnAdmissible_iff_euclidean _).mpr
  intro j
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hs0 := Real.sqrt_nonneg (2 : ℝ)
  fin_cases j <;>
    simp [firstHaar, EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs,
      Real.sqrt_le_one, abs_of_nonneg hs0] <;> nlinarith

-- Every signing of this explicit 2 × 2 matrix has one row of magnitude √2.
example : ENNReal.ofReal (Real.sqrt 2) ≤ dimensionConstant 2 := by
  refine le_trans ?_ ((dimensionConstant_le_iff _ _).mp le_rfl firstHaar firstHaar_admissible)
  obtain ⟨x, hx⟩ := discrepancy_attained firstHaar
  rw [hx]
  apply ENNReal.ofReal_le_ofReal
  let v := firstHaar.mulVec (fun j => signValue (x j))
  have hv (j : Fin 2) : signValue (x j) = 1 ∨ signValue (x j) = -1 := by
    apply abs_eq_abs.mp
    simpa only [abs_one] using abs_signValue (x j)
  have hpos : |Real.sqrt 2| = Real.sqrt 2 := abs_of_nonneg (Real.sqrt_nonneg _)
  have hneg : |-(Real.sqrt 2 / 2) + -(Real.sqrt 2 / 2)| = Real.sqrt 2 := by
    rw [← neg_add, abs_neg, add_halves, hpos]
  have hrow : ∃ i, |v i| = Real.sqrt 2 := by
    rcases hv 0 with h0 | h0 <;> rcases hv 1 with h1 | h1
    · exact ⟨0, by simp [v, firstHaar, dotProduct, Fin.sum_univ_two, h0, h1]⟩
    · exact ⟨1, by simp [v, firstHaar, dotProduct, Fin.sum_univ_two, h0, h1]⟩
    · exact ⟨1, by simpa [v, firstHaar, dotProduct, Fin.sum_univ_two, h0, h1] using hneg⟩
    · exact ⟨0, by simpa [v, firstHaar, dotProduct, Fin.sum_univ_two, h0, h1] using hneg⟩
  obtain ⟨i, hi⟩ := hrow
  rw [← hi, ← Real.norm_eq_abs]
  exact norm_le_pi_norm v i

example :
    ENNReal.ofReal
      ((2 : ℝ) ^ (-(1 : ℝ) / 2) + ∑ a ∈ Finset.Icc (1 : ℕ) 1, (2 : ℝ) ^ (-(a : ℝ) / 2)) ≤
      dimensionConstant (2 ^ 1) := by
  simpa only [Nat.cast_one] using
    kuniskyInfinitelyManyDimensionsLowerBound_iff.mp
      kuniskyInfinitelyManyDimensionsLowerBound_holds 1

end MathlibExtTest.KuniskyKomlosLowerBound
