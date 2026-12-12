/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.HoffmanPolynomial
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Matrix Polynomial

namespace HoffmanPolynomialTest

-- A weighted directed cycle has period three. A witness of degree two recovers all ones,
-- even though the matrix is not symmetric, not primitive, and its row sums are two, not one.
private def cycle : Matrix (Fin 3) (Fin 3) ℝ := !![0, 2, 0; 0, 0, 2; 2, 0, 0]

private lemma cycle_witness :
    ∃ p : ℂ[X], aeval (cycle.map (algebraMap ℝ ℂ)) p = Matrix.of (fun _ _ ↦ (1 : ℂ)) := by
  refine ⟨1 + C (1 / 2) * X + C (1 / 4) * X ^ 2, ?_⟩
  simp only [map_add, map_one, map_mul, aeval_C, aeval_X, map_pow, ← Algebra.smul_def]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [cycle, pow_two, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]

example : cycle.IsIrreducible := by
  have hn (i j : Fin 3) : 0 ≤ cycle i j := by fin_cases i <;> fin_cases j <;> norm_num [cycle]
  exact ((Matrix.exists_aeval_eq_ones_iff_irreducible_of_nonneg (by decide) cycle hn).1
    cycle_witness).1

-- Every entry is positive and both row sums are three, but the column sums are two and four.
-- Row regularity alone is not enough.
example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 2; 1, 2]
    ¬ ∃ p : ℂ[X], aeval (A.map (algebraMap ℝ ℂ)) p = Matrix.of (fun _ _ ↦ (1 : ℂ)) := by
  intro A h
  have hn (i j : Fin 2) : 0 ≤ A i j := by fin_cases i <;> fin_cases j <;> norm_num [A]
  obtain ⟨_, c, hc⟩ := (Matrix.exists_aeval_eq_ones_iff_irreducible_of_nonneg
    (by decide) A hn).1 h
  have h0 := (hc 0).2
  have h1 := (hc 1).2
  norm_num [A, Fin.sum_univ_two] at h0 h1
  linarith

-- The identity has perfectly balanced sums, but its off-diagonal entries stay zero in every
-- positive power. Thus irreducibility cannot be dropped either.
example : ¬ ∃ p : ℂ[X], aeval ((1 : Matrix (Fin 2) (Fin 2) ℝ).map (algebraMap ℝ ℂ)) p =
    Matrix.of (fun _ _ ↦ (1 : ℂ)) := by
  intro h
  have hn (i j : Fin 2) : 0 ≤ (1 : Matrix (Fin 2) (Fin 2) ℝ) i j := by
    simp [Matrix.one_apply]; split <;> norm_num
  have hir := ((Matrix.exists_aeval_eq_ones_iff_irreducible_of_nonneg (by decide) 1 hn).1 h).1
  obtain ⟨k, _, hk⟩ := (isIrreducible_iff_exists_pow_pos hn).mp hir 0 1
  simp at hk

end HoffmanPolynomialTest
