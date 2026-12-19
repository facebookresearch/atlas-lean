/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.SeparatedHybridGainThreshold
import Mathlib.Tactic

/-! # Separated gains along a capped hybrid profile

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.3, hybrid argument, p. 226. Vadhan telescopes successive acceptance differences in a hybrid sequence. The sharp spacing-sensitive converse with heterogeneous caps is derived here. -/

namespace SeparatedHybridGainThresholdTest
open MathlibExt.Probability.SeparatedHybridGainThreshold

example : profile (fun _ ↦ 3) 1 2 2 4=1 ∧ profile (fun _ ↦ 3) 1 2 2 3=3 := by
  norm_num [profile]

end SeparatedHybridGainThresholdTest
