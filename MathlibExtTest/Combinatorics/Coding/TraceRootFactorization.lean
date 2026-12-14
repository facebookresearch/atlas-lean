/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Coding.TraceRootFactorization
import Mathlib.Tactic

open MathlibExt.Combinatorics.Coding Polynomial Finset

namespace MathlibExtTest.Combinatorics.Coding.TraceRootFactorization

private abbrev K := GaloisField 2 2

-- In the four-element field the prime subfield is exactly the set of trace-zero elements.
-- The other quadratic has the two remaining field elements, both of trace one.
example : (∀ x : K, Algebra.trace (ZMod 2) K x = 0 ↔ x = 0 ∨ x = 1) ∧
    Nat.card {x : K // (X ^ 2 + X - 1 : K[X]).IsRoot x} = 2 := by
  have e : binaryTracePolynomial K 2 = X ^ 2 + X := by
    simp [binaryTracePolynomial, sum_range_succ, add_comm]
  have h := (binaryTracePolynomial_root_fibers (F := K) (t := 2) (by decide)
    (GaloisField.card 2 2 (by decide))).2
  constructor
  · intro x
    have hx := (h 0).1 x
    simp only [map_zero, sub_zero, e, IsRoot.def, eval_add, eval_pow, eval_X] at hx
    rw [← hx, show x ^ 2 + x = x * (x - 1) by rw [CharTwo.sub_eq_add]; ring,
      mul_eq_zero, sub_eq_zero]
  · simpa only [map_one, e, show (2 : ℕ) ^ (2 - 1) = 2 by decide] using (h 1).2

-- For an odd extension degree the two roots 0 and 1 instead land in different fibers.
example : let T := binaryTracePolynomial (GaloisField 2 3) 3
    T.IsRoot 0 ∧ (T - 1).IsRoot 1 ∧ ¬ T.IsRoot 1 := by
  intro T
  have he : T.eval 1 = 1 := by
    simp [T, binaryTracePolynomial, sum_range_succ, CharTwo.add_self_eq_zero]
  simp only [IsRoot.def, he, eval_sub, eval_one, sub_self, one_ne_zero, not_false_eq_true,
    and_true]
  simp [T, binaryTracePolynomial, sum_range_succ]

end MathlibExtTest.Combinatorics.Coding.TraceRootFactorization
