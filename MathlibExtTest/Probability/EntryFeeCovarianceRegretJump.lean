/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.EntryFeeCovarianceRegretJump
import Mathlib.Tactic

/-! # Hedging a covariance uncertainty with a setup fee

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, Computational Problem 2.23, p. 24. Vadhan estimates an oracle mean. The two measurement streams here have different marginal variances and a cost charged only to a combined estimate. -/

namespace EntryFeeCovarianceRegretJumpTest
open MathlibExt.Probability.EntryFeeCovarianceRegretJump

example : cost 2 (1/4) (-2) (1/3) = 1/4 ∧ cost 2 (1/4) 2 0 = 1 := by norm_num [cost]

end EntryFeeCovarianceRegretJumpTest
