/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.TwoLayerRetainedCoinMarginals
import Mathlib.Tactic

/-! # Conditional bit marginals across two Hamming layers

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, independent finite draws, pp. 24–25; §2.2.3, repetition, pp. 22–23. Vadhan uses independent repetitions. The two-layer censoring inverse and endpoint obstruction are proved here. -/

namespace TwoLayerRetainedCoinMarginalsTest
open MathlibExt.Probability.TwoLayerRetainedCoinMarginals
example : mass ({∅, {true}} : Finset (Finset Bool)) (fun _ ↦ 2) {true} = 2/3 := by
  norm_num [mass]
end TwoLayerRetainedCoinMarginalsTest
