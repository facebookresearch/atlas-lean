/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.SingleBankCubicJitterGain
import Mathlib.Tactic

/-! # Joint mean and uncalibrated spread of a displaced polynomial word

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1.3, Construction 5.14, p. 139. Vadhan evaluates polynomial messages at field points. The two real-key jitter locations, asymmetry and unknown scale on variance are imposed here. -/

namespace SingleBankCubicJitterGainTest
open MathlibExt.InformationTheory.SingleBankCubicJitterGain

example : channels 1 0 0 0 1 0 1 0 1 = (4, 16) ∧
    channels 0 1 0 (-4) 2 0 (1/4) 0 3 = (9, 36) := by norm_num [channels]

end SingleBankCubicJitterGainTest
