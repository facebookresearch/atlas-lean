/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.AdjacentQuotaCertificateLottery
import Mathlib.Tactic

/-! # Randomized call quotas for two one-sided certificates

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.2.3, Theorem 2.21, p. 22. Vadhan treats error reduction by independent repetition. This allocation randomizes the whole count before the certificate race, rather than choosing a test by an independent coin at each step. -/

namespace AdjacentQuotaCertificateLotteryTest
open MathlibExt.Probability.AdjacentQuotaCertificateLottery

example := adjacent (r := 1 / 2) (s := 1 / 2) (by constructor <;> norm_num)
  (by constructor <;> norm_num) 3 1 (by decide) (by decide) (by norm_num) (by norm_num)

end AdjacentQuotaCertificateLotteryTest
