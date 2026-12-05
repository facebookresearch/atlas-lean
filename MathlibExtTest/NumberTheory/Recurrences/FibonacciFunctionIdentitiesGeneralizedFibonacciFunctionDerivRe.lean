/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.FibonacciFunctionIdentitiesGeneralizedFibonacciFunctionDerivRe
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.NormNum
import MathlibExt.NumberTheory.Recurrences.LucasFibonacciTelescoping

namespace MathlibExtTest.NumberTheory.Recurrences.FibonacciFunctionIdentitiesGeneralizedFibonacciFunctionDerivRe

open MetaMathlibExt

private def fibW : ℤ → ℝ := fun j => (Int.fib j : ℝ)

private theorem fibW_rec (j : ℤ) : fibW (j + 2) = 1 * fibW (j + 1) + fibW j := by
  have h := Int.fib_add_two j
  simp only [fibW, one_mul]
  rw [add_comm ((Int.fib (j + 1) : ℝ)) _, ← Int.cast_add, ← h]

private noncomputable def σfib : ℝ := (1 + √(1 ^ 2 + 4)) / 2

private noncomputable def τfib : ℝ := (1 - √(1 ^ 2 + 4)) / 2

-- The Fibonacci case at a positive index on a non-principal branch.
example : (deriv (fun x : ℝ => ((((fibW 1 - fibW 0 * τfib) * σfib ^ x : ℝ) : ℂ) -
      ((fibW 1 - fibW 0 * σfib : ℝ) : ℂ) * (((-τfib) ^ x : ℝ) : ℂ) *
        Complex.exp (Real.pi * (2 * (1 : ℤ) + 1) * x * Complex.I)) / (√(1 ^ 2 + 4) : ℝ))
    ((2 : ℤ) : ℝ)).re =
    3 / √(1 ^ 2 + 4) * Real.log σfib := by
  have hfib : fibW (2 + 1) + fibW (2 - 1) = 3 := by
    simp only [fibW, show (2 : ℤ) + 1 = 3 by decide, show (2 : ℤ) - 1 = 1 by decide,
      show Int.fib 3 = 2 by decide, show Int.fib 1 = 1 by decide]
    norm_num
  have h := generalizedFibonacci_function_deriv_re fibW 1 fibW_rec σfib τfib rfl rfl 1 2
  rwa [hfib] at h

-- The Fibonacci case at a negative index on the principal branch.
example : (deriv (fun x : ℝ => ((((fibW 1 - fibW 0 * τfib) * σfib ^ x : ℝ) : ℂ) -
      ((fibW 1 - fibW 0 * σfib : ℝ) : ℂ) * (((-τfib) ^ x : ℝ) : ℂ) *
        Complex.exp (Real.pi * (2 * (0 : ℤ) + 1) * x * Complex.I)) / (√(1 ^ 2 + 4) : ℝ))
    ((-1 : ℤ) : ℝ)).re =
    -1 / √(1 ^ 2 + 4) * Real.log σfib := by
  have hfib : fibW (-1 + 1) + fibW (-1 - 1) = -1 := by
    simp only [fibW, show (-1 : ℤ) + 1 = 0 by decide, show (-1 : ℤ) - 1 = -2 by decide,
      show Int.fib 0 = 0 by decide, show Int.fib (-2) = -1 by decide]
    norm_num
  have h := generalizedFibonacci_function_deriv_re fibW 1 fibW_rec σfib τfib rfl rfl 0 (-1)
  rwa [hfib] at h

end MathlibExtTest.NumberTheory.Recurrences.FibonacciFunctionIdentitiesGeneralizedFibonacciFunctionDerivRe
