/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.AnchorMergeCounterOrders
import Mathlib.Tactic

/-! # Three coincidence counters on anchored bucket merges

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.3, static bucket hashing, p. 67. Vadhan describes static hashing into buckets. The three calibrated merge counts and identification from three distinct leaves are derived here. -/

namespace AnchorMergeCounterOrdersTest
open MathlibExt.Combinatorics.AnchorMergeCounterOrders

example : counters 2 3 1 1 1 = (6,18,60) := by norm_num [counters]

end AnchorMergeCounterOrdersTest
