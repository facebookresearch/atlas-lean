/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Polynomial.KasselReutenauerSquareDivisibility
import Mathlib.Tactic.NormNum

/-! # Tests for square divisibility of the Kassel–Reutenauer polynomials -/

open Polynomial

namespace MetaMathlibExt

-- The pair (13, 5) has residues (1, 2), so the fifth linear factor is required.
example : X * (X + 1) * (X ^ 2 - 4) * (X - 1) ∣
    kasselReutenauerPoly 65 ^ 2 - kasselReutenauerPoly 13 ^ 2 * kasselReutenauerPoly 5 ^ 2 :=
  (kasselReutenauerPoly_sq_sub_dvd 13 5 (by decide) (by decide) (by decide)).2 (by decide)

-- At the exceptional ordered pair (2,5), the base divisor persists but the extra factor fails.
example : X * (X + 1) * (X ^ 2 - 4) ∣
    kasselReutenauerPoly 10 ^ 2 - kasselReutenauerPoly 2 ^ 2 * kasselReutenauerPoly 5 ^ 2 :=
  (kasselReutenauerPoly_sq_sub_dvd 2 5 (by decide) (by decide) (by decide)).1

private def atOne : ℕ → ℤ
  | 0 => 1
  | 1 => 2
  | n + 2 => atOne (n + 1) - atOne n

private theorem eval_partial_one (k : ℕ) : (chebyshevCPartialSum k).eval 1 = atOne k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [chebyshevCPartialSum_zero, atOne]
  | one => simp [chebyshevCPartialSum_one_two.1, atOne]
  | more n hi hj =>
    rw [chebyshevCPartialSum_recurrence (n + 1) (by omega), Nat.add_sub_cancel, eval_sub, eval_mul,
      eval_X, one_mul, hj, hi, atOne]

example : ¬ (X - 1) ∣ kasselReutenauerPoly 10 ^ 2 -
    kasselReutenauerPoly 2 ^ 2 * kasselReutenauerPoly 5 ^ 2 := by
  have h (n : ℕ) (hn : 1 ≤ n) :=
    congrArg (eval (1 : ℤ)) (kasselReutenauerPoly_eq_oddDivisor_sum n hn)
  simp only [eval_sub, eval_finsetSum, eval_partial_one] at h
  have h₂ : (kasselReutenauerPoly 2).eval 1 = 2 := (h 2 (by decide)).trans (by decide)
  have h₅ : (kasselReutenauerPoly 5).eval 1 = -4 := (h 5 (by decide)).trans (by decide)
  have h₁₀ : (kasselReutenauerPoly 10).eval 1 = -2 := (h 10 (by decide)).trans (by decide)
  intro hd
  obtain ⟨q, hq⟩ := hd
  have hz := congrArg (eval (1 : ℤ)) hq
  norm_num [h₂, h₅, h₁₀] at hz

end MetaMathlibExt
