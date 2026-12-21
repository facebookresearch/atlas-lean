/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.LastCoinHybridAdvantageBand
import Mathlib.Tactic

/-! # Full-switch advantage invisible to one-coordinate averaging

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.3.1, hybrid argument, p. 226. Vadhan replaces one sample at a time in a hybrid argument. Here averaging one designated coordinate at its reference law must hide the test under every deterministic pinning of the others. -/

namespace LastCoinHybridAdvantageBandTest
open MathlibExt.Probability.LastCoinHybridAdvantageBand

example : score (fun _ : Bool ↦ (2:ℝ)) (1/3) (1/12) {true} = 1/6 := by norm_num [score]

end LastCoinHybridAdvantageBandTest
