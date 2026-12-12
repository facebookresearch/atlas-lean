/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.RankOneIdempotentSum
import Mathlib.LinearAlgebra.Matrix.Notation

open Matrix

namespace MathlibExtTest.LinearAlgebra.Matrix.RankOneIdempotentSum

private abbrev Decomp {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :=
  ∃ P : Fin k → Matrix (Fin n) (Fin n) ℂ, (∀ i, P i * P i = P i ∧ (P i).rank = 1) ∧
    A = ∑ i, P i

-- Identity plus a nonzero square-zero matrix: not itself idempotent, but exactly two rank-one
-- idempotents suffice, even though the repeated eigenvalue has a nontrivial Jordan block.
example : let A : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 0, 1];
    A * A ≠ A ∧ Decomp A 2 := by
  intro A; constructor
  · intro eq; have e := congrFun (congrFun eq 0) 1
    norm_num [A, Matrix.mul_apply, Fin.sum_univ_two] at e
  · exact (exists_sum_rankOne_idempotents_iff A 2).mpr
      ⟨by simpa using A.rank_le_card_width, by norm_num [A, trace_fin_two]⟩

-- The number of summands may exceed the matrix dimension: the one-by-one matrix [5] needs
-- five rank-one summands and cannot use four.
example : let A : Matrix (Fin 1) (Fin 1) ℂ := !![5]; Decomp A 5 ∧ ¬ Decomp A 4 := by
  intro A; have rk : A.rank ≤ 1 := by simpa using A.rank_le_card_width
  constructor
  · exact (exists_sum_rankOne_idempotents_iff A 5).mpr ⟨by omega, by simp [A, trace]⟩
  · intro h; have e := ((exists_sum_rankOne_idempotents_iff A 4).mp h).2
    norm_num [A, trace] at e

-- Integral trace is not enough: trace one cannot pay for two independent image directions.
example : let A : Matrix (Fin 2) (Fin 2) ℂ := !![2, 0; 0, -1]; A.trace = 1 ∧ ¬ Decomp A 1 := by
  intro A; constructor
  · norm_num [A, trace_fin_two]
  · intro h; have bound := ((exists_sum_rankOne_idempotents_iff A 1).mp h).1
    have det : A.det ≠ 0 := by norm_num [A, det_fin_two]
    rw [rank_of_det_ne_zero det] at bound
    norm_num at bound

-- Empty sum at k = 0, also in dimension zero.
example : Decomp (0 : Matrix (Fin 0) (Fin 0) ℂ) 0 :=
  (exists_sum_rankOne_idempotents_iff ..).mpr (by simp)

end MathlibExtTest.LinearAlgebra.Matrix.RankOneIdempotentSum
