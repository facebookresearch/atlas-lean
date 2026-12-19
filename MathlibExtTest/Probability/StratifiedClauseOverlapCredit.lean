/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.StratifiedClauseOverlapCredit
import Mathlib.Tactic

/-! # Stratified overlap credit for two clauses

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.3, clause occurrence sampling, p. 30. Vadhan samples clause-assignment occurrences to estimate a DNF count. Separate strata, fractional credit and the sharp joint allocation rule are derived here. -/

namespace StratifiedClauseOverlapCreditTest
open MathlibExt.Probability.StratifiedClauseOverlapCredit

example : risk 4 2 1 (4/5) 1 2=4/5 := by norm_num [risk]

end StratifiedClauseOverlapCreditTest
