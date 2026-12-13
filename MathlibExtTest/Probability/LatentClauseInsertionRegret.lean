/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.LatentClauseInsertionRegret
import Mathlib.Tactic

/-! # Robust insertion in a two-type witness scan

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.3, first satisfied clause, p. 30. Vadhan assigns each satisfying input to its first satisfied clause. The latent-type sequential-cost model and minimax randomization over insertion positions are derived here. -/

namespace LatentClauseInsertionRegretTest
open MathlibExt.Probability.LatentClauseInsertionRegret

example : cost (1/2) (1/4) 1 2 (1/2) 2= -1/2 := by norm_num [cost,Finset.sum_range_succ]

end LatentClauseInsertionRegretTest
