/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.DilutedPairCollisionGain
import Mathlib.Tactic

/-! # Uniform replacement in pair-conditioned collision meters

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.2, collision probability, p. 180. Vadhan interprets collision probability as independent-draw agreement. The local fair replacement and the gain calibration from pair-only readings are defined here. -/

namespace DilutedPairCollisionGainTest
open MathlibExt.Probability.DilutedPairCollisionGain

example : excess (1/2) 1 3 = excess 1 3 5 ∧ excess (1/2) 1 2 ≠ excess 1 3 4 := by
  norm_num [excess]

end DilutedPairCollisionGainTest
