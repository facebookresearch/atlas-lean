/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.WitnessRemovalThinningFiber
import Mathlib.Tactic

/-! # Missed detections versus silent scans after witness removal

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.3, Computational Problem 2.33, pp. 29–30. Vadhan counts satisfying assignments using clause witnesses. The deletion control, binomial retention and dropout identifiability are derived here. -/

namespace WitnessRemovalThinningFiberTest
open MathlibExt.Probability.WitnessRemovalThinningFiber

example : ((scans (Polynomial.C 1) (1/2) (1/2)).1).eval 0=3/4 := by norm_num [scans]

end WitnessRemovalThinningFiberTest
