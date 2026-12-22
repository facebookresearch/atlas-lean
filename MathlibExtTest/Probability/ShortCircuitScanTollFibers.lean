/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ShortCircuitScanTollFibers
import Mathlib.Tactic

/-! # Anonymous baselines in short-circuit scans

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.2.3, repeated randomized decisions, pp. 22–23. Vadhan discusses repeated decisions. These order contrasts charge a different toll and continuation probability to each inspection. -/

namespace ShortCircuitScanTollFibersTest
open MathlibExt.Probability.ShortCircuitScanTollFibers

example : cost (fun _ : Bool ↦ (1:ℝ)/2) (fun i ↦ if i then 4 else 2) [true,false] = 5 := by
  norm_num [cost]

end ShortCircuitScanTollFibersTest
