/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.LazySquareCurrentError
import Mathlib.Tactic

/-! # Edge current from two lazy squares

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, walk transition matrices, p. 36. Vadhan uses a transition matrix for a directed walk. Recovery of one-step current from noisy two-step lazy observations is proved here. -/

namespace LazySquareCurrentErrorTest
open MathlibExt.Probability.LazySquareCurrentError
example (w : Bool → ℝ) : readout w 1 true false (1/3) = 0 := by
  simp [readout, current, ← add_smul]
end LazySquareCurrentErrorTest
