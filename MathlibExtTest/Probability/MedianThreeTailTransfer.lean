/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MedianThreeTailTransfer
import Mathlib.Tactic

/-! # Tail transfer under a median of three

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.2.3, Proposition 2.22, pp. 22–23; §2.3.1, Computational Problem 2.23, p. 24. Vadhan proves a complexity-theoretic error-amplification statement by Boolean majority. This calculation treats the median of real reports and keeps the two tails of a closed acceptance interval separate. -/

open MathlibExt.Probability.MedianThreeTailTransfer
namespace MedianThreeTailTransferTest
-- A tied pair at an endpoint remains there even with a far outlier on either side.
example : middle 1 1 100=1 ∧ middle 1 (-50) 1=1 := by norm_num [middle]
end MedianThreeTailTransferTest
