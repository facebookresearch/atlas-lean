/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.PairRoundingCovarianceLedger
import Mathlib.Tactic

/-! # Pairwise covariance accounting for dependent rounding

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, Proposition 3.28, p. 68. Vadhan controls averages with pairwise independent observations. This finite tree instead gives nonpositive covariance between distinct terminal coordinates, with an exact per-pair correction. -/

open MathlibExt.Probability.PairRoundingCovarianceLedger
namespace PairRoundingCovarianceLedgerTest
-- Starting with two halves, transfer ±1/2 with equal probability. Exactly one of the
-- two coordinates is selected. The marginals remain halves but the joint mass is zero.
private noncomputable def t : Plan Bool :=
  .move false true (by decide) (1/2) (1/2) (-1/2) (by norm_num) (by norm_num) .stop .stop
example : expect (fun _ ↦ 1/2) (fun x ↦ x true) t = 1/2 ∧ debit false true t=1/4 := by
  norm_num [t,expect,debit,MathlibExt.Probability.PairRoundingCovarianceLedger.sign]
end PairRoundingCovarianceLedgerTest
