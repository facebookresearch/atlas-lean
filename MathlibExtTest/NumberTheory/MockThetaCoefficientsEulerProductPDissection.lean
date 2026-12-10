/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.MockThetaCoefficientsEulerProductPDissection

namespace MathlibExtTest.NumberTheory.MockThetaCoefficientsEulerProductPDissection

open PowerSeries MetaMathlibExt

-- At five the dissection takes the `else` branch (`c = -1`) with four ordinary rows.
example : (let c : ℤ := if 5 % 6 = 1 then ((5 : ℤ) - 1) / 6 else (-(5 : ℤ) - 1) / 6
    qEulerProduct 1 =
        ∑ t ∈ (Finset.Icc (-(((5 : ℤ) - 1) / 2)) (((5 : ℤ) - 1) / 2)).erase c,
          (-1) ^ t.natAbs * X ^ ((3 * t ^ 2 + t) / 2).toNat *
            ramanujanThetaMonomial (-1) ((3 * (5 : ℤ) ^ 2 + (6 * t + 1) * 5) / 2).toNat
              ((3 * (5 : ℤ) ^ 2 - (6 * t + 1) * 5) / 2).toNat +
          (-1) ^ c.natAbs * X ^ ((5 ^ 2 - 1) / 24) * qEulerProduct (5 ^ 2)) :=
  (eulerProduct_p_dissection 5 (by decide) (by decide)).1

-- At seven the dissection takes the `then` branch (`c = 1`) with six ordinary rows.
example : (let c : ℤ := if 7 % 6 = 1 then ((7 : ℤ) - 1) / 6 else (-(7 : ℤ) - 1) / 6
    qEulerProduct 1 =
        ∑ t ∈ (Finset.Icc (-(((7 : ℤ) - 1) / 2)) (((7 : ℤ) - 1) / 2)).erase c,
          (-1) ^ t.natAbs * X ^ ((3 * t ^ 2 + t) / 2).toNat *
            ramanujanThetaMonomial (-1) ((3 * (7 : ℤ) ^ 2 + (6 * t + 1) * 7) / 2).toNat
              ((3 * (7 : ℤ) ^ 2 - (6 * t + 1) * 7) / 2).toNat +
          (-1) ^ c.natAbs * X ^ ((7 ^ 2 - 1) / 24) * qEulerProduct (7 ^ 2)) :=
  (eulerProduct_p_dissection 7 (by decide) (by decide)).1

-- A non-central offset differs from the central offset modulo five.
example : ¬ (3 * (2 : ℤ) ^ 2 + 2) / 2 ≡ ((5 : ℤ) ^ 2 - 1) / 24 [ZMOD 5] :=
  (eulerProduct_p_dissection 5 (by decide) (by decide)).2 2 (by decide)

-- A non-central offset differs from the central offset modulo seven.
example : ¬ (3 * (2 : ℤ) ^ 2 + 2) / 2 ≡ ((7 : ℤ) ^ 2 - 1) / 24 [ZMOD 7] :=
  (eulerProduct_p_dissection 7 (by decide) (by decide)).2 2 (by decide)

-- Hence the two offsets are unequal as integers.
example : (3 * (2 : ℤ) ^ 2 + 2) / 2 ≠ ((5 : ℤ) ^ 2 - 1) / 24 := by
  have h := (eulerProduct_p_dissection 5 (by decide) (by decide)).2 2 (by decide)
  intro heq
  apply h
  rw [heq]
  exact Int.ModEq.refl _

end MathlibExtTest.NumberTheory.MockThetaCoefficientsEulerProductPDissection
