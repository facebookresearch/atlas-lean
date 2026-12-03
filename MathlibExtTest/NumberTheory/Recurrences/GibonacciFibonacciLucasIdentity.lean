/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.GeneralizedFibonacciIdentities
import MathlibExt.NumberTheory.Recurrences.GibonacciFibonacciLucasIdentity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.NatFib

open MetaMathlibExt

private def fibReal (j : ℤ) : ℝ := Int.fib j

private theorem fibReal_recurrence (j : ℤ) :
    fibReal (j + 2) = fibReal (j + 1) + fibReal j := by
  simpa only [fibReal, Int.cast_add] using congrArg (fun a : ℤ => (a : ℝ))
    ((Int.fib_add_two j).trans (add_comm _ _))

-- At k = 1, the right-hand sign is positive.
example (G : ℤ → ℝ) (hG : ∀ j : ℤ, G (j + 2) = G (j + 1) + G j) :
    5 * G 1 - (G 2 + G 0) = 2 * (G 1 + G (-1)) := by
  simpa [fibReal, Int.fib_two] using
    (five_fib_mul_gibonacci_sub_lucas_mul
      (fun m => fibReal (m - 1) + fibReal (m + 1)) (fun _ => rfl) G hG 1 0)

-- The identity also holds at a negative Fibonacci index.
example : 5 * fibReal (-1) - (-1 : ℝ) * (fibReal 0 + fibReal (-2)) = 4 := by
  have h := five_fib_mul_gibonacci_sub_lucas_mul
    (fun m => fibReal (m - 1) + fibReal (m + 1)) (fun _ => rfl) fibReal fibReal_recurrence (-1) 0
  norm_num [fibReal] at h ⊢

-- At k = -2 and r = 1 with G = F, both sides evaluate to -1 independently.
example : fibReal ((-2 : ℤ) + 1 + 1) + fibReal ((-2 : ℤ) + 1 - 1) = -1 := by
  norm_num [fibReal, Int.fib, Int.even_iff]

example :
    (fibReal ((-2 : ℤ) - 1) + fibReal ((-2 : ℤ) + 1)) * fibReal (1 + 1) +
      (fibReal ((-2 : ℤ) - 1 - 1) + fibReal ((-2 : ℤ) - 1 + 1)) * fibReal 1 = -1 := by
  norm_num [fibReal, Int.fib, Int.even_iff]

example :
    fibReal ((-2 : ℤ) + 1 + 1) + fibReal ((-2 : ℤ) + 1 - 1) =
      (fibReal ((-2 : ℤ) - 1) + fibReal ((-2 : ℤ) + 1)) * fibReal (1 + 1) +
        (fibReal ((-2 : ℤ) - 1 - 1) + fibReal ((-2 : ℤ) - 1 + 1)) * fibReal 1 :=
  gibonacci_add_gibonacci_eq_lucas_combination
    (fun m => fibReal (m - 1) + fibReal (m + 1)) (fun _ => rfl) fibReal fibReal_recurrence (-2) 1

private noncomputable def alternatingSeed (i : ℤ) : ℝ := if i % 2 = 0 then 3 else 1

-- For p = 0 the roots are ±1. A = 4 and B = -2; the companion is 6 at -1 and 2 at 2.
example :
    (alternatingSeed 1 - alternatingSeed 0 * (-1)) * (1 : ℝ) ^ (-1 : ℤ) +
      (alternatingSeed 1 - alternatingSeed 0 * 1) * (-1 : ℝ) ^ (-1 : ℤ) = 6 ∧
    alternatingSeed 0 + alternatingSeed (-2) = 6 ∧
    (alternatingSeed 1 - alternatingSeed 0 * (-1)) * (1 : ℝ) ^ (2 : ℤ) +
      (alternatingSeed 1 - alternatingSeed 0 * 1) * (-1 : ℝ) ^ (2 : ℤ) = 2 ∧
    alternatingSeed 3 + alternatingSeed 1 = 2 := by
  norm_num [alternatingSeed, Int.emod_neg, Int.reduceNeg, Int.reduceMod]

example :
    (alternatingSeed 1 - alternatingSeed 0 * (-1)) * (1 : ℝ) ^ (-1 : ℤ) +
      (alternatingSeed 1 - alternatingSeed 0 * 1) * (-1 : ℝ) ^ (-1 : ℤ) =
      alternatingSeed 0 + alternatingSeed (-2) := by
  have hrec (i : ℤ) :
      alternatingSeed (i + 2) = 0 * alternatingSeed (i + 1) + alternatingSeed i := by
    have hm : (i + 2) % 2 = i % 2 := by omega
    simp [alternatingSeed, hm]
  have hs : Real.sqrt ((0 : ℝ) ^ 2 + 4) = 2 := by
    rw [show (0 : ℝ) ^ 2 + 4 = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  exact generalizedFibonacci_binet_add_eq_add alternatingSeed 0 hrec 1 (-1)
    (by rw [hs]; norm_num) (by rw [hs]; norm_num) (-1)
