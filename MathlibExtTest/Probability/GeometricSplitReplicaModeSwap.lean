/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.GeometricSplitReplicaModeSwap
import Mathlib.Tactic

/-! # A shared split clock and persistent replica modes

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, walk transitions, p. 36. Vadhan describes a walk through its step operator. Geometric splitting and normalized replica-mode records with private calibrations are introduced here. -/

namespace GeometricSplitReplicaModeSwapTest
open MathlibExt.Probability.GeometricSplitReplicaModeSwap

example : mode (1/2) (1/4) 2 = mode (1/4) (1/2) 2 := by norm_num [mode]

end GeometricSplitReplicaModeSwapTest
