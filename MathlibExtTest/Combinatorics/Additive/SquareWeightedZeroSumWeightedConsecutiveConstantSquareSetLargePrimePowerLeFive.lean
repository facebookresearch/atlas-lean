/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.SquareWeightedZeroSumWeightedConsecutiveConstantSquareSetLargePrimePowerLeFive

/-!
# Tests for the square-weighted consecutive bound

Check the bound at `7 ^ 4` and `11 ^ 6`, and derive it for exponents `2 * k` with `k ≥ 2`.

## References

* Krishnendu Paul and Shameek Paul, *Square-Weighted Zero-Sum Constants*, Journal of Integer
  Sequences 27 (2024), Article 24.6.6, Theorem 34.
-/

namespace MathlibExtTest.Combinatorics.Additive.SquareWeightedZeroSumWeightedConsecutiveConstantSquareSetLargePrimePowerLeFive

open MetaMathlibExt

example : weightedConsecutiveConstant (7 ^ 4) (squareSet (7 ^ 4)) ≤ 5 :=
  weightedConsecutiveConstant_squareSet_largePrimePower_le_five 7 4
    (by decide) (by decide) (by decide) (by decide)

example : weightedConsecutiveConstant (11 ^ 6) (squareSet (11 ^ 6)) ≤ 5 :=
  weightedConsecutiveConstant_squareSet_largePrimePower_le_five 11 6
    (by decide) (by decide) (by decide) (by decide)

example (p k : ℕ) (hp : p.Prime) (hpSeven : 7 ≤ p) (hk : 2 ≤ k) :
    weightedConsecutiveConstant (p ^ (2 * k)) (squareSet (p ^ (2 * k))) ≤ 5 :=
  weightedConsecutiveConstant_squareSet_largePrimePower_le_five p (2 * k) hp hpSeven
    (even_two_mul k) (by omega)

end MathlibExtTest.Combinatorics.Additive.SquareWeightedZeroSumWeightedConsecutiveConstantSquareSetLargePrimePowerLeFive
