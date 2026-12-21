/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.SaturatedShiftHalfArcProfile
import Mathlib.Tactic

/-! # All shift discrepancies from a saturated neighbor audit

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, *Foundations and Trends in Theoretical Computer Science*, Vol. 7, Nos. 1–3 (2011), §6.1.1, Definition 6.2, p. 169. Vadhan defines statistical difference by testing events. Here the comparisons are translations of one cyclic law. -/

namespace SaturatedShiftHalfArcProfileTest
open MathlibExt.Probability.SaturatedShiftHalfArcProfile

example : leak 4 (fun i ↦ if i%4<2 then 1/2 else 0) 2 = 2 := by
  norm_num [leak,Finset.sum_range_succ]

end SaturatedShiftHalfArcProfileTest
