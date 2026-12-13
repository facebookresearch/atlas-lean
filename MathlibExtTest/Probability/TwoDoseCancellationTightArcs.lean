/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.TwoDoseCancellationTightArcs
import Mathlib.Tactic

/-! # Tight arcs for two-dose cancellation ratios

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.1, Definition 6.2, p. 169. Vadhan defines statistical difference by event tests. These relative loss readings compare two controlled pair-pooling experiments. -/

namespace TwoDoseCancellationTightArcsTest
open MathlibExt.Probability.TwoDoseCancellationTightArcs

example : contrast 0 1 = contrast 0 3 ∧ contrast 0 (1/2) ≠ contrast 0 3 := by
  norm_num [contrast]

end TwoDoseCancellationTightArcsTest
