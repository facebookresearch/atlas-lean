/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.DeletedOracleVarianceRoot
import Mathlib.Tactic

/-! # Deleting one weighted oracle score at a time

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, Computational Problem 2.23, p. 24. Vadhan estimates an oracle average. This inverse uses a deck of conditional statistics from named omissions. -/

namespace DeletedOracleVarianceRootTest
open MathlibExt.Probability.DeletedOracleVarianceRoot

example : report 2 1 (1/2) 1=(3,0) := by norm_num [report]

end DeletedOracleVarianceRootTest
