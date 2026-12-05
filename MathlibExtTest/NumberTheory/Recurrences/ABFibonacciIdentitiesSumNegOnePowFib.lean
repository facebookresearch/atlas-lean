/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.ABFibonacciIdentitiesSumNegOnePowFib

open MathlibExt.NumberTheory.Recurrences.ABFibonacciIdentitiesWanted

namespace MathlibExtTest.NumberTheory.Recurrences.ABFibonacciIdentitiesSumNegOnePowFib

-- `F₀ - F₂ + F₄ = 0 - 1 + 3 = 2 = (L₅ - 1) / 5 = (11 - 1) / 5`.
example : ∑ i ∈ Finset.range 3, (-1 : ℂ) ^ i * fibAB 1 1 (2 * i) =
    ((-1) ^ 2 * lucasAB 1 1 (2 * 2 + 1) - 1) / 5 :=
  (sum_neg_one_pow_fib 2).1

-- `L₀ - L₂ = 2 - 3 = -1 = -F₃ + 1`.
example : ∑ i ∈ Finset.range 2, (-1 : ℂ) ^ i * lucasAB 1 1 (2 * i) =
    (-1) ^ 1 * fibAB 1 1 (2 * 1 + 1) + 1 :=
  (sum_neg_one_pow_fib 1).2.1

-- The odd-indexed sums at `n = 2`.
example : ∑ i ∈ Finset.range 3, (-1 : ℂ) ^ i * fibAB 1 1 (2 * i + 1) =
    ((-1) ^ 2 * lucasAB 1 1 (2 * 2 + 2) + 2) / 5 :=
  (sum_neg_one_pow_fib 2).2.2.1

example : ∑ i ∈ Finset.range 3, (-1 : ℂ) ^ i * lucasAB 1 1 (2 * i + 1) =
    (-1) ^ 2 * fibAB 1 1 (2 * 2 + 2) :=
  (sum_neg_one_pow_fib 2).2.2.2

end MathlibExtTest.NumberTheory.Recurrences.ABFibonacciIdentitiesSumNegOnePowFib
