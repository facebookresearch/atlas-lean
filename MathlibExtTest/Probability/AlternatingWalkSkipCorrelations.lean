/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.AlternatingWalkSkipCorrelations
import Mathlib.Tactic

/-! # Alternating walk correlations with a skipped step

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, random-walk transitions, p. 36. Vadhan describes walk evolution by transition matrices. The alternating sign-increment experiment and its identification threshold are derived here. -/

namespace AlternatingWalkSkipCorrelationsTest
open MathlibExt.Probability.AlternatingWalkSkipCorrelations
example (n : ℕ) : lag (1/4) (3/4) (5/8) n=lag (3/8) (1/2) (1/2) n := by
  exact (identify (1/4) (3/4) (5/8) (3/8) (1/2) (1/2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.2 n
end AlternatingWalkSkipCorrelationsTest
