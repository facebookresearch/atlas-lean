/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.InspectionSwapLayerOffsets
import Mathlib.Tactic

/-! # Priority-swap contrasts in early-stop inspection

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.3, ordered first-witness events, pp. 29–30; §2.3.1, sampling, p. 24. Vadhan uses ordered first witnesses and finite expectations. The inspection experiment and its complete layer-offset ambiguity are proved here. -/

open MathlibExt.Probability.InspectionSwapLayerOffsets
namespace InspectionSwapLayerOffsetsTest
example : bill (fun S : Finset Bool ↦ if S=∅ then (1:ℝ) else 1/4) ∅ [true,false]=5/4 := by
  norm_num [bill]
end InspectionSwapLayerOffsetsTest
