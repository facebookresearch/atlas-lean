/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ExceptionalDeletionOracleHedge
import Mathlib.Tactic

/-! # Oracle effort under an unknown single deletion

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, Computational Problem 2.23, p. 24. Vadhan estimates an oracle average. Here the target reconditions on the surviving strata, whereas one sampling design must serve all deletions. -/

namespace ExceptionalDeletionOracleHedgeTest
open MathlibExt.Probability.ExceptionalDeletionOracleHedge

example : risk (1/2) (1/2) (1/2) = 2 ∧ risk (1/2) (1/2) (1/4) = 4/3 := by
  norm_num [risk]

end ExceptionalDeletionOracleHedgeTest
