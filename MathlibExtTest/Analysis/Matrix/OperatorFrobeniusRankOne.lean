/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Matrix.OperatorFrobeniusRankOne
import Mathlib.Analysis.Complex.Basic

namespace MathlibExtTest.Analysis.Matrix.OperatorFrobeniusRankOne

open scoped Matrix.Norms.Frobenius

-- Rectangular complex outer products have rank at most one, including when either factor is zero.
example (u : Fin 2 → ℂ) (v : Fin 3 → ℂ) :
    let A := _root_.Matrix.vecMulVec u v
    ‖A.toEuclideanLin.toContinuousLinearMap‖ = ‖A‖ := by
  exact (Matrix.opNorm_eq_frobenius_iff_rank_le_one _).mpr (Matrix.rank_vecMulVec_le u v)

-- The zero matrix is a counterexample to the unqualified rank-one wording.
example : let A : Matrix (Fin 1) (Fin 1) ℝ := 0
    ‖A.toEuclideanLin.toContinuousLinearMap‖ = ‖A‖ ∧ A.rank ≠ 1 := by simp

-- The identity in dimension two has rank two, so equality fails.
example : let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    ‖A.toEuclideanLin.toContinuousLinearMap‖ ≠ ‖A‖ := by
  intro A h
  have hr := (Matrix.opNorm_eq_frobenius_iff_rank_le_one A).mp h
  norm_num [A] at hr

end MathlibExtTest.Analysis.Matrix.OperatorFrobeniusRankOne
