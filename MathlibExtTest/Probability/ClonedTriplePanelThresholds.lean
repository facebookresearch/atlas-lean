/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ClonedTriplePanelThresholds
import Mathlib.Tactic

/-! # Majority and split probabilities with partial vote reuse

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.2.3, independent repetitions and majority, pp. 22–23. Vadhan amplifies by independent majority votes. The partial-copy model and its threshold calibration are proved here. -/

open MathlibExt.Probability.ClonedTriplePanelThresholds
namespace ClonedTriplePanelThresholdsTest
example : panel (1/2) 0 (1/2)=(1/2,3/8) := by norm_num [panel]
end ClonedTriplePanelThresholdsTest
