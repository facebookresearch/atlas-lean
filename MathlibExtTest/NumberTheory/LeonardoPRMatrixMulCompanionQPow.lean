/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Matrix.Mul
import MathlibExt.NumberTheory.LeonardoPCompanionQPowApply

namespace MathlibExtTest.NumberTheory.LeonardoPRMatrixMulCompanionQPow

open MathlibExt.NumberTheory.LeonardoPWanted

-- At p = 2 the two pairs of arguments t, t - 2 and t - 1, t - 5 have equal parity.
private def paritySeed (t : ℤ) : ℤ := if t % 2 = 0 then 1 else 0

private theorem paritySeed_rec (t : ℤ) :
    paritySeed t = paritySeed (t - 1) + paritySeed (t - 2) - paritySeed (t - 5) := by
  simp [paritySeed, show (t - 2) % 2 = t % 2 by omega,
    show (t - 5) % 2 = (t - 1) % 2 by omega]

-- At m = 2 the first column uses 1 + 0 - 1; column 1 selects the old column 0.
-- Compute both product entries and both shifted entries without the shift theorem.
example :
    (rMatrix 2 paritySeed 2 * companionQ 2 ^ 1) 0 0 = 0 ∧
    (rMatrix 2 paritySeed 2 * companionQ 2 ^ 1) 0 1 = 1 ∧
    rMatrix 2 paritySeed 3 0 0 = 0 ∧ rMatrix 2 paritySeed 3 0 1 = 1 := by
  norm_num [pow_one, Matrix.mul_apply, Fin.sum_univ_succ, rMatrix_apply, companionQ_apply, paritySeed]

example : rMatrix 2 paritySeed 2 * companionQ 2 ^ 2 = rMatrix 2 paritySeed 4 :=
  rMatrix_mul_companionQ_pow 2 (by decide) paritySeed
    (by
      intro t
      have ht : t - 2 * (2 : ℤ) - 1 = t - 5 := by omega
      simpa only [Nat.cast_ofNat, ht] using paritySeed_rec t) 2 2 (by decide)

end MathlibExtTest.NumberTheory.LeonardoPRMatrixMulCompanionQPow
