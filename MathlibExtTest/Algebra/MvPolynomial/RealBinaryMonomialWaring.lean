/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.MvPolynomial.RealBinaryMonomialWaring
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace RealBinaryMonomialWaringTest
open MvPolynomial Finset
private abbrev P := MvPolynomial (Fin 2) ℝ
private noncomputable abbrev x : P := X 0
private noncomputable abbrev y : P := X 1
private abbrev rep (a b r : ℕ) := ∃ c u v : Fin r → ℝ,
  x ^ a * y ^ b = ∑ i, C (c i) * (C (u i) * x + C (v i) * y) ^ (a + b)

-- The middle monomial of a binary quartic requires four signed real fourth powers.
example : rep 2 2 4 ∧ ¬ rep 2 2 3 := by
  have h := isLeast_real_waring_binary_monomial 2 2 (by decide) (by decide)
  exact ⟨h.1, fun e ↦ (by decide : ¬ 4 ≤ 3) (h.2 e)⟩

-- At degree two the signs are essential: a difference of squares represents xy,
-- whereas no sum of squares with nonnegative coefficients can take its value at (1,-1).
example : x * y = C (1 / 4 : ℝ) * (x + y) ^ 2 - C (1 / 4 : ℝ) * (x - y) ^ 2 := by
  have four : (C (4 : ℝ) : P) = 4 := map_ofNat C 4
  have h : (C (1 / 4 : ℝ) : P) * 4 = 1 := by rw [← four, ← map_mul]; norm_num
  linear_combination -x * y * h

example (r : ℕ) (c u v : Fin r → ℝ) (hc : ∀ i, 0 ≤ c i) :
    x * y ≠ ∑ i, C (c i) * (C (u i) * x + C (v i) * y) ^ 2 := by
  intro e
  have atPoint := congrArg (eval (![1, -1] : Fin 2 → ℝ)) e
  have eq : -1 = ∑ i, c i * (u i - v i) ^ 2 := by
    simpa [x, y, eval_sum, sub_eq_add_neg] using atPoint
  have nn := sum_nonneg (s := univ) (fun i _ ↦ mul_nonneg (hc i) (sq_nonneg (u i - v i)))
  linarith

end RealBinaryMonomialWaringTest
