/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GeneralizedTauRegularPartitionCardTwentyfiveRegularModEqMulSigma

/-!
# Tests for 25-regular partitions modulo 5

The count at 25, where a part first becomes excluded by 25-regularity, has residue 2 modulo 5.

Source: S. Sriram and A. David Christopher, *Congruences Relating Regular Partition Functions, a
Generalized Tau Function, and Partition Function Weighted Composition Sums*, INTEGERS 24 (2024),
Article A39 (arXiv:2509.26559), Corollary 3.
-/

namespace MathlibExtTest.NumberTheory.GeneralizedTauRegularPartitionCardTwentyfiveRegularModEqMulSigma

example : ((Nat.Partition.restricted 25 (¬ 25 ∣ ·)).card : ℤ) ≡ 2 [ZMOD 5] := by
  have h := MetaMathlibExt.card_twentyfive_regular_modEq_mul_sigma 25 (by decide)
  have hs : ArithmeticFunction.sigma 1 (25 + 1) = 42 := by decide
  have hr : ((25 + 1 : ℕ) : ℤ) * (ArithmeticFunction.sigma 1 (25 + 1) : ℤ) ≡ 2 [ZMOD 5] := by
    rw [hs]
    decide
  exact h.trans hr

end MathlibExtTest.NumberTheory.GeneralizedTauRegularPartitionCardTwentyfiveRegularModEqMulSigma
