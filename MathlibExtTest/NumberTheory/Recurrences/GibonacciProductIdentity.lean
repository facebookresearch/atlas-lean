/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Int.Fib.Basic
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.Recurrences.GibonacciProductIdentity

/-! # Tests of the product identity for two gibonacci sequences -/

namespace MetaMathlibExt

private def fibReal (j : ℤ) : ℝ := Int.fib j
private def lucasReal (j : ℤ) : ℝ := 2 * fibReal (j + 1) - fibReal j

private theorem fibReal_rec (j : ℤ) : fibReal (j + 2) = fibReal (j + 1) + fibReal j := by
  simp only [fibReal, Int.fib_add_two, Int.cast_add, add_comm]

private theorem lucasReal_rec (j : ℤ) : lucasReal (j + 2) = lucasReal (j + 1) + lucasReal j := by
  unfold lucasReal
  rw [show j + 2 + 1 = (j + 1) + 2 by omega, fibReal_rec (j + 1), fibReal_rec j]
  ring

-- Both signed terms contribute when k - r is negative and odd.
example : 5 * fibReal (-2) * lucasReal (-1) -
    (fibReal (-1) + fibReal (-3)) * (lucasReal 0 + lucasReal (-2)) = -10 := by
  have h := five_gibonacci_mul_sub_two_gibonacci fibReal lucasReal fibReal_rec lucasReal_rec
    (-2) 1 2
  convert h using 1 <;> norm_num [fibReal, lucasReal, Int.fib]

-- At k = r, the first sequence has nonzero initial values at both 0 and 1.
example : 5 * lucasReal 2 * fibReal (-1) -
    (lucasReal 3 + lucasReal 1) * (fibReal 0 + fibReal (-2)) = 20 := by
  have h := five_gibonacci_mul_sub_two_gibonacci lucasReal fibReal lucasReal_rec fibReal_rec
    2 2 (-1)
  convert h using 1 <;> norm_num [fibReal, lucasReal, Int.fib]

end MetaMathlibExt
