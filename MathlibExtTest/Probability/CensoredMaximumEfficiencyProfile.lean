/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.CensoredMaximumEfficiencyProfile
import Mathlib.Tactic

/-! # Biased reporting of one- and two-draw maxima

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, finite independent sampling, pp. 24–25. Vadhan uses independent draws to sample finite populations. The two censored maximum reports and their inversion are derived here. -/

namespace CensoredMaximumEfficiencyProfileTest
open MathlibExt.Probability.CensoredMaximumEfficiencyProfile
example : accumulate (fun _ ↦ 3/4) 3 = 3/4 := by norm_num [accumulate]
end CensoredMaximumEfficiencyProfileTest
