/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.ABFibonacciIdentitiesSumNegOnePowKLucasAB

open MathlibExt.NumberTheory.Recurrences.ABFibonacciIdentitiesWanted

namespace MathlibExtTest.NumberTheory.Recurrences.ABFibonacciIdentitiesSumNegOnePowKLucasAB

-- At `k = 1`, `m = 1` and `n = 1`: `L₂ - L₄ = 3 - 7 = -4 = -F₅ + F₁`.
example : (∑ i ∈ Finset.range 2, (-1 : ℂ) ^ i * lucasAB 1 1 (2 * (i + 1))) =
    (-1) ^ 1 * fibAB 1 1 (2 * (1 + 1) + 1) + fibAB 1 1 (2 * 1 - 1) :=
  sum_neg_one_pow_k_lucasAB 1 1 1 le_rfl

-- The single-term case `n = 0` is `L_{2m} = F_{2m+1} + F_{2m-1}`, here at `k = 2` and `m = 2`.
example : lucasAB 2 1 4 = fibAB 2 1 5 + fibAB 2 1 3 := by
  simpa using sum_neg_one_pow_k_lucasAB 2 2 0 (by norm_num)

end MathlibExtTest.NumberTheory.Recurrences.ABFibonacciIdentitiesSumNegOnePowKLucasAB
