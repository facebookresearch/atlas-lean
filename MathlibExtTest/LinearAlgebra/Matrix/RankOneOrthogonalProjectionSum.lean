/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.RankOneOrthogonalProjectionSum
import Mathlib.LinearAlgebra.Matrix.Notation

open Matrix
open scoped ComplexOrder

namespace MathlibExtTest.LinearAlgebra.Matrix.RankOneOrthogonalProjectionSum

private abbrev HasSum {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (k : ℕ) :=
  ∃ u : Fin k → EuclideanSpace ℂ ι, (∀ j, ‖u j‖ = 1) ∧
    ∑ j, vecMulVec (u j).ofLp (star (u j).ofLp) = A

-- A positive matrix with nonintegral eigenvalues is a sum of two projections; the two ranges
-- cannot be orthogonal, since in that case the sum would be idempotent.
example : let A := diagonal (![3 / 2, 1 / 2] : Fin 2 → ℂ)
    HasSum A 2 ∧ A * A ≠ A := by
  dsimp only
  constructor
  · apply (exists_sum_unit_outerProducts_iff _ _).mpr
    refine ⟨PosSemidef.diagonal ?_, ?_, (rank_le_card_width _).trans_eq (Fintype.card_fin 2)⟩
    · intro i; fin_cases i <;> norm_num [Complex.le_def]
    · simp [trace_diagonal, Fin.sum_univ_two]; norm_num
  · intro h
    have h' := congrFun (congrFun h 0) 0
    norm_num [diagonal_mul_diagonal] at h'

-- Trace one and positivity alone do not suffice: the rank is two.
example : ¬ HasSum (diagonal (![1 / 2, 1 / 2] : Fin 2 → ℂ)) 1 := by
  intro h
  have hr := ((exists_sum_unit_outerProducts_iff _ _).mp h).2.2
  rw [rank_diagonal, Fintype.card_subtype] at hr
  have all : (Finset.univ.filter fun i : Fin 2 ↦ (![1 / 2, 1 / 2] i : ℂ) ≠ 0) = Finset.univ := by
    ext i; fin_cases i <;> norm_num
  rw [all] at hr
  simp at hr

-- Integer trace and the rank bound do not replace positivity.
example : ¬ HasSum (diagonal (![-1, 3] : Fin 2 → ℂ)) 2 := by
  intro h
  have bad := posSemidef_diagonal_iff.mp ((exists_sum_unit_outerProducts_iff _ _).mp h).1 0
  norm_num [Complex.le_def] at bad

-- More summands than the ambient dimension, and the empty sum.
example : HasSum (diagonal (fun _ : Fin 1 ↦ (3 : ℂ))) 3 := by
  apply (exists_sum_unit_outerProducts_iff _ _).mpr
  exact ⟨PosSemidef.diagonal (by intro i; norm_num [Complex.le_def]), by simp [trace_diagonal],
    (rank_le_card_width _).trans (by decide)⟩

example {ι : Type*} [Fintype ι] : HasSum (0 : Matrix ι ι ℂ) 0 :=
  (exists_sum_unit_outerProducts_iff _ _).mpr ⟨PosSemidef.zero, by simp, by simp⟩

end MathlibExtTest.LinearAlgebra.Matrix.RankOneOrthogonalProjectionSum
