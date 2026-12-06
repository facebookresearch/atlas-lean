/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Order.BigOperators.SqSumEqCardMulSumSq
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-! # Tests for the equality case of the bound on a squared finite sum

A constant family attains `(∑ f)² = #s ∑ f²`; the family `(0, 1)` does not; and `(1, 5, 1)`
attains it on `{0, 2}`, where it is constant, though it is not constant on all of `Fin 3`. -/

namespace MathlibExtTest.Algebra.Order.BigOperators.SqSumEqCardMulSumSq

/-- A constant family attains equality. -/
example : (∑ _i : Fin 3, (2 : ℝ)) ^ 2 =
    (Finset.univ : Finset (Fin 3)).card * ∑ _i : Fin 3, (2 : ℝ) ^ 2 :=
  (Finset.sq_sum_eq_card_mul_sum_sq_iff _ _).2 fun _ _ _ _ => rfl

/-- The family `(0, 1)` is not constant, so the bound is strict. -/
example : (∑ i, ![(0 : ℝ), 1] i) ^ 2 ≠
    (Finset.univ : Finset (Fin 2)).card * ∑ i, ![(0 : ℝ), 1] i ^ 2 := by
  rw [Ne, Finset.sq_sum_eq_card_mul_sum_sq_iff]
  intro h
  have := h 0 (Finset.mem_univ _) 1 (Finset.mem_univ _)
  norm_num at this

/-- `(1, 5, 1)` attains equality on `{0, 2}`, where it is constant. -/
example : (∑ i ∈ ({0, 2} : Finset (Fin 3)), ![(1 : ℝ), 5, 1] i) ^ 2 =
    ({0, 2} : Finset (Fin 3)).card * ∑ i ∈ ({0, 2} : Finset (Fin 3)), ![(1 : ℝ), 5, 1] i ^ 2 := by
  refine (Finset.sq_sum_eq_card_mul_sum_sq_iff _ _).2 fun i hi j hj => ?_
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> rfl

end MathlibExtTest.Algebra.Order.BigOperators.SqSumEqCardMulSumSq
