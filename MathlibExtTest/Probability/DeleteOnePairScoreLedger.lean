/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.DeleteOnePairScoreLedger
import Mathlib.Tactic

/-! # Delete-one dispersion of pair averages

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, second moments, pp. 68–69. Vadhan treats averages of sampled values. The finite delete-one identities for scores of observation pairs are proved here. -/

open MathlibExt.Probability.DeleteOnePairScoreLedger
namespace DeleteOnePairScoreLedgerTest
-- For a three-observation table with every off-diagonal score one, deleting one leaves
-- precisely the two surviving ordered distinct pairs.
example : remaining (fun i j : Fin 3 ↦ if i=j then (0:ℝ) else 1) 0=2 := by
  norm_num [remaining,Fin.sum_univ_succ]
end DeleteOnePairScoreLedgerTest
