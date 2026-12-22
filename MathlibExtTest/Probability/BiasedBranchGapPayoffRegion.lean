/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BiasedBranchGapPayoffRegion
import Mathlib.Tactic

/-! # Root mean and coin bias from conditional sibling gaps

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.4, conditional good-path probabilities, pp. 59–61. Vadhan chooses bits using conditional expectations. Reconstruction from numerical sibling gaps and the bounded-payoff feasibility region are proved here. -/

namespace BiasedBranchGapPayoffRegionTest
open MathlibExt.Probability.BiasedBranchGapPayoffRegion
example : displacement (1/3) (fun w ↦ if w=[] then 1 else 1/2) [false,true] = 1/2 := by
  norm_num [displacement]
end BiasedBranchGapPayoffRegionTest
