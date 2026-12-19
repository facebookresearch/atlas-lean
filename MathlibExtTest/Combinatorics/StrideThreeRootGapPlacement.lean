/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.StrideThreeRootGapPlacement

/-! # Short-gap contributions to a paired root test

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.1, Lemma 2.4, univariate polynomial tests, p. 14. Vadhan bounds the miss probability of polynomial identity tests using roots. The cyclic correlated-key run/gap placement problem is derived here. -/

namespace StrideThreeRootGapPlacementTest
open MathlibExt.Combinatorics.StrideThreeRootGapPlacement

example : score 5 {0,1} {0,1}=3 ∧ score 5 {0,1} {0,1,2}=4 := by decide

end StrideThreeRootGapPlacementTest
