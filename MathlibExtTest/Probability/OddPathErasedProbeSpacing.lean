/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.OddPathErasedProbeSpacing
import Mathlib.Tactic

/-! # Worst one-probe loss on a path with protected ends

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3, Computational Problem 2.23, p. 24. Vadhan formulates estimation of an oracle average by sampling. The interval placement problem here uses the squared-gap cost after one deletion. -/

namespace OddPathErasedProbeSpacingTest
open MathlibExt.Probability.OddPathErasedProbeSpacing

example : loss 3 (fun _ ↦ 9) (fun _ ↦ 8) 1 false = 660 := by
  norm_num [loss,Finset.sum_range_succ]

end OddPathErasedProbeSpacingTest
