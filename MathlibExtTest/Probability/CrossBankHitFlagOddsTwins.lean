/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.CrossBankHitFlagOddsTwins
import Mathlib.Tactic

/-! # Cross-bank agreement selection and normalization

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.3, address tests, p. 67. Vadhan tests table membership at a named address. This independent hit-flag agreement cohort and its two-bank inversion are derived here. -/

namespace CrossBankHitFlagOddsTwinsTest
open MathlibExt.Probability.CrossBankHitFlagOddsTwins

example : mass (1/5) (1/5) (1/2) (1/2)=1 ∧ mass (1/2) (1/2) (1/5) (1/5)=1 := by
  norm_num [mass]

end CrossBankHitFlagOddsTwinsTest
