/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FareyRankInvFormula

open MathlibExt.NumberTheory.FareyNumeratorWanted

namespace MathlibExtTest.NumberTheory.FareyRankInvFormula

-- `F_5` has `1/5, 1/4, 1/3, 2/5` below `1/2`, so the rank of `1/2` is `4`.
example : fareyRank 5 (1 / 2) = 4 := by decide +kernel

-- At `n = 5` and `k = 2` the sums run over `j ≤ 2` and the right-hand side is
-- `5 * (1 + 1/2) - 2 * (1 + 1) - (0 - 1/2) = 4`, the rank found above.
example : (fareyRank 5 (1 / (2 : ℕ)) : ℚ) =
    (5 : ℕ) * ∑ j ∈ Finset.Icc 1 (5 / 2), (Nat.totient j : ℚ) / j -
      (2 : ℕ) * ∑ j ∈ Finset.Icc 1 (5 / 2), (Nat.totient j : ℚ) -
      ∑ j ∈ Finset.Icc 1 (5 / 2), ∑ d ∈ j.divisors,
        (ArithmeticFunction.moebius d : ℚ) * (((5 % d : ℕ) : ℚ) / d) :=
  fareyRank_inv_formula 2 5 (by norm_num) (by norm_num)

end MathlibExtTest.NumberTheory.FareyRankInvFormula
