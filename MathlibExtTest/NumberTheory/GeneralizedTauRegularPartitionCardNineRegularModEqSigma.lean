/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GeneralizedTauRegularPartitionCardNineRegularModEqSigma

/-!
# Tests for the 9-regular partition divisor-sum congruence

The positive sizes 9, 11, and 21 give residues two, zero, and one. Each size permits
parts divisible by nine in unrestricted partitions, so the restriction affects the count.

## References

S. Sriram and A. David Christopher, *Congruences Relating Regular Partition Functions,
a Generalized Tau Function, and Partition Function Weighted Composition Sums*,
INTEGERS 24 (2024), Article A39 (arXiv:2509.26559).
-/

namespace MathlibExtTest.NumberTheory.GeneralizedTauRegularPartitionCardNineRegularModEqSigma

example : ((Nat.Partition.restricted 9 (¬ 9 ∣ ·)).card : ℤ) ≡ 2 [ZMOD 3] := by
  have h := MetaMathlibExt.card_nine_regular_modEq_sigma 9 (by decide)
  have hs : ArithmeticFunction.sigma 1 (3 * 9 + 1) = 56 := by decide +kernel
  rw [hs] at h
  exact h.trans (by decide)

example : ((Nat.Partition.restricted 11 (¬ 9 ∣ ·)).card : ℤ) ≡ 0 [ZMOD 3] := by
  have h := MetaMathlibExt.card_nine_regular_modEq_sigma 11 (by decide)
  have hs : ArithmeticFunction.sigma 1 (3 * 11 + 1) = 54 := by decide +kernel
  rw [hs] at h
  exact h.trans (by decide)

example : ((Nat.Partition.restricted 21 (¬ 9 ∣ ·)).card : ℤ) ≡ 1 [ZMOD 3] := by
  have h := MetaMathlibExt.card_nine_regular_modEq_sigma 21 (by decide)
  have hs : ArithmeticFunction.sigma 1 (3 * 21 + 1) = 127 := by decide +kernel
  rw [hs] at h
  exact h.trans (by decide)

end MathlibExtTest.NumberTheory.GeneralizedTauRegularPartitionCardNineRegularModEqSigma
