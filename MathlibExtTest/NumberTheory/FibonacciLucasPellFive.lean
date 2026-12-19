/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FibonacciLucasPellFive
import Mathlib.Tactic

open MetaMathlibExt

-- 5 is picked up by the negative sign: 5·5²−4 = 121.
example : ∃ n, Nat.fib n = 5 := (fib_mem_iff_five_mul_sq_add_or_sub_four 5).mpr
  (Or.inr ⟨11, by norm_num⟩)

-- At Fibonacci value one, the two signs give different Lucas coordinates.
example : ((3 : ℤ) ^ 2 - 5 * 1 ^ 2 = 4) ∧ ((1 : ℤ) ^ 2 - 5 * 1 ^ 2 = -4) :=
  ⟨((pell_five_four_fibonacci_lucas_iff 3 1).1.mpr ⟨1, by decide⟩),
   ((pell_five_four_fibonacci_lucas_iff 1 1).2.mpr ⟨0, by decide⟩)⟩

example : (9 : ℤ) ^ 2 - 5 * 4 ^ 2 = 1 :=
  (pell_five_unit_fibonacci_lucas_iff 9 4).1.mpr ⟨1, by decide⟩
