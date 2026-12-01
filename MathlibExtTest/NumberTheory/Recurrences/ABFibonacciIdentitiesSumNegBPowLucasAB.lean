/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.ABFibonacciIdentitiesSumNegBPowLucasAB

open MathlibExt.NumberTheory.Recurrences.ABFibonacciIdentitiesWanted

namespace MathlibExtTest.NumberTheory.Recurrences.ABFibonacciIdentitiesSumNegBPowLucasAB

-- For `n = 2`: `b² L₁ - b L₃ + L₅ = F₆`, spelled out at `(a, b) = (1, 1)`.
example : (∑ i ∈ Finset.range 3, (-1 : ℂ) ^ (2 - i) * lucasAB 1 1 (2 * i + 1)) = fibAB 1 1 6 :=
  (sum_neg_b_pow_lucasAB 1 1 one_ne_zero 2).1

-- The even-indexed sum at `(a, b) = (2, 3)` and `n = 1`.
example : (∑ i ∈ Finset.range 2, (-3 : ℂ) ^ (1 - i) * lucasAB 2 3 (2 * i)) =
    fibAB 2 3 3 + (-3) ^ 1 :=
  (sum_neg_b_pow_lucasAB 2 3 (by norm_num) 1).2

-- The recurrence at `n = 0` is `L₀ = F₁ + 1`.
example : lucasAB 5 7 0 = fibAB 5 7 1 + 1 := by
  simpa using (sum_neg_b_pow_lucasAB 5 7 (by norm_num) 0).2

end MathlibExtTest.NumberTheory.Recurrences.ABFibonacciIdentitiesSumNegBPowLucasAB
