/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.EdgeTargetSamplerHallThreshold
import Mathlib.Tactic

/-! # Uniform minimax proposals for unknown edge targets

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.4, Definition 3.29, p. 71. Vadhan defines an averaging sampler. Here a single importance proposal must protect against a graph of two-address targets. -/

namespace EdgeTargetSamplerHallThresholdTest
open MathlibExt.Probability.EdgeTargetSamplerHallThreshold

example : risk (fun i : Bool ↦ if i then 2 else 1/2) true false > 2 := by norm_num [risk]

end EdgeTargetSamplerHallThresholdTest
