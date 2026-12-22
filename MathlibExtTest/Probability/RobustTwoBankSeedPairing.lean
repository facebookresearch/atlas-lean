/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.RobustTwoBankSeedPairing
import Mathlib.Tactic

/-! # Uniform bias bands for pooled seed labels

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.2.1, seed and hash output, p. 178. Vadhan keeps the hash label alongside its output. The two-bank pairing experiment and its exact feasibility test are derived here. -/

namespace RobustTwoBankSeedPairingTest
open MathlibExt.Probability.RobustTwoBankSeedPairing
example : pooled (1/4) (1/3) (2/3) = 7/12 := by norm_num [pooled]
end RobustTwoBankSeedPairingTest
