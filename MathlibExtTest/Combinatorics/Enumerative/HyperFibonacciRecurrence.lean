/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.HyperFibonacciRecurrence
import Mathlib.Tactic.NormNum

open MetaMathlibExt

-- Order zero and order three have the same initial values.
example : hyperFibonacci 0 0 = 0 ∧ hyperFibonacci 0 1 = 1 ∧
    hyperFibonacci 3 0 = 0 ∧ hyperFibonacci 3 1 = 1 := by
  norm_num [hyperFibonacci_zero, hyperFibonacci_succ, Finset.sum_range_succ]

-- At order one and index zero the correction is 1: the first three values are 0, 1, 2.
example : hyperFibonacci 1 2 = hyperFibonacci 1 1 + hyperFibonacci 1 0 + 1 := by
  norm_num [hyperFibonacci_zero, hyperFibonacci_succ, Finset.sum_range_succ, Nat.fib_add_two]

-- At order three and index two the correction is 10: the three values are 4, 11, 25.
example : hyperFibonacci 3 4 = hyperFibonacci 3 3 + hyperFibonacci 3 2 + 10 := by
  norm_num [hyperFibonacci_zero, hyperFibonacci_succ, Finset.sum_range_succ, Nat.fib_add_two]

-- Client example: specialize the public theorem at that nonconstant binomial correction.
example : hyperFibonacci 3 4 = hyperFibonacci 3 3 + hyperFibonacci 3 2 + 10 := by
  simpa [Nat.choose] using (hyperFibonacci_recurrence 2 2).2.2
