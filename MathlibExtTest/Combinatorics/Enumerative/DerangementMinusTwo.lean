/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.DerangementMinusTwo
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.Linarith

/-! # Specializing the derangement cycle sum at one

Direct evaluation of the cleared identity at `X = 1` says only `0 = 0`. Differentiate
twice before evaluating to recover the cycle sum, including its cancellation at size four.
-/

namespace MetaMathlibExt.DerangementMinusTwoTest

open Polynomial Equiv Finset

private noncomputable abbrev S (n : ℕ) : ℤ[X] :=
  ∑ σ ∈ univ.filter (fun σ : Perm (Fin n) ↦ ∀ i, σ i ≠ i),
    X ^ excedanceCount n σ * (-2) ^ σ.cycleType.card

example (k : ℕ) : (S (k + 4)).eval 1 = 2 ^ (k + 2) * ((k : ℤ) + 3) * k := by
  have h := derangement_excedance_cycle_sum_neg_two (k + 4) (by omega)
  change (X - 1) ^ 2 * S (k + 4) = _ at h
  rw [show k + 4 - 1 = k + 3 by omega] at h
  have c : (2 : ℤ[X]) ^ (k + 3) = C ((2 : ℤ) ^ (k + 3)) := by simp
  rw [c] at h
  have h' := congrArg (fun p : ℤ[X] ↦ (derivative (derivative p)).eval 1) h
  simp only [derivative_mul, derivative_add, derivative_sub, derivative_neg, derivative_C,
    derivative_X, derivative_one, derivative_ofNat, derivative_pow_succ,
    eval_add, eval_mul, eval_neg, eval_sub, eval_C, eval_X, eval_one, eval_zero, eval_ofNat,
    eval_pow, one_pow, sub_self, zero_pow (by decide : 2 ≠ 0), zero_mul,
    zero_add, add_zero, sub_zero, mul_one, map_zero] at h'
  push_cast at h'
  simp only [pow_succ] at h' ⊢
  nlinarith only [h']

-- The cancellation at 1 is genuine: the size-four weight polynomial is not zero.
example : S 4 = -2 * X * (X - 1) ^ 2 := by
  have h := derangement_excedance_cycle_sum_neg_two 4 (by decide)
  apply mul_left_cancel₀ (pow_ne_zero 2 (X_sub_C_ne_zero (1 : ℤ)))
  change (X - 1) ^ 2 * S 4 = _
  change (X - 1) ^ 2 * S 4 = _ at h
  rw [h]; norm_num; ring

-- Enumerate all four-letter words, independently of the polynomial identity. Among the
-- derangements, involutions have two cycles; the other six permutations are four-cycles.
private def sizeFourCount (j : ℕ) (invol : Bool) : ℕ :=
  ((univ : Finset (Fin 4 → Fin 4)).filter fun f ↦ Function.Injective f ∧
    (∀ i, f i ≠ i) ∧ (univ.filter (fun i ↦ i < f i)).card = j ∧
    decide (∀ i, f (f i) = i) = invol).card

example : ([1, 2, 3].map fun j ↦ (sizeFourCount j false, sizeFourCount j true)) =
    [(1, 0), (4, 3), (1, 0)] := by decide +kernel

end MetaMathlibExt.DerangementMinusTwoTest
