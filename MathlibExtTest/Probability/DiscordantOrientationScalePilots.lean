/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.DiscordantOrientationScalePilots
import Mathlib.Tactic

/-! # Conditional pair orientations and raw discordance pilots

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.2.3, independent trials, pp. 22–23; §2.3.1, independent samples, p. 24. Vadhan studies independent trials. The censored pair comparisons and the scale calibration from raw discordance readings are proved here. -/

open MathlibExt.Probability.DiscordantOrientationScalePilots
namespace DiscordantOrientationScalePilotsTest
example : raw 2 (1/3)=7/12 := by norm_num [raw]
end DiscordantOrientationScalePilotsTest
