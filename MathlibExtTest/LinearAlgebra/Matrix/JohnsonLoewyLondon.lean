/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.JohnsonLoewyLondon
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Matrix

-- Add a loop to each vertex of a directed triangle. The diagonal is constant, but
-- equality holds at length two, not at length three: there is no nonconstant two-step
-- return, whereas traversing the directed triangle contributes at length three.
private abbrev A : Matrix (Fin 3) (Fin 3) ℝ := !![1, 1, 0; 0, 1, 1; 1, 0, 1]

private lemma nonneg (i j) : 0 ≤ A i j := by fin_cases i <;> fin_cases j <;> norm_num [A]

example : (∀ f : Fin 2 → Fin 3, (∀ j, 0 < A (f j) (f (j + 1))) → ∃ i, ∀ j, f j = i) ∧
    A.trace ^ 3 < 3 ^ 2 * (A ^ 3).trace := by
  have e : A.trace ^ 2 = 3 * (A ^ 2).trace := by
    norm_num [A, trace, diag, pow_two, Matrix.mul_apply, Fin.sum_univ_three]
  have walks := (trace_pow_eq_card_pow_mul_trace_pow_iff A nonneg 1 0).mp (by simpa using e)
  constructor
  · simpa using walks.2
  · norm_num [A, trace, diag, pow_succ, Matrix.mul_apply, Fin.sum_univ_three, one_apply]

-- The two hypotheses in the criterion are independent. A diagonal matrix has no
-- nonconstant supported walk, yet unequal diagonal entries force strictness.
example :
    let D : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 2]
    D.trace ^ 2 < 2 * (D ^ 2).trace := by
  intro D
  norm_num [D, trace, diag, diagonal_pow, Fin.sum_univ_two]

-- Equality can depend on the inner power as well. A transposition squared is the identity,
-- so the order-two JLL bound for s₂ and s₄ is an equality rather than a strict inequality.
example :
    let P : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
    (P ^ 2).trace ^ 2 ≤ 2 * (P ^ 4).trace ∧ (P ^ 2).trace ^ 2 = 2 * (P ^ 4).trace := by
  intro P
  have pos (i j) : 0 ≤ P i j := by fin_cases i <;> fin_cases j <;> norm_num [P]
  refine ⟨by simpa using trace_pow_le_card_pow_mul_trace_pow P pos 2 2 (by decide), ?_⟩
  norm_num [P, trace, diag, pow_succ, Matrix.mul_apply, Fin.sum_univ_two, one_apply]
