/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.BlindCrossbankTurntablePeriod
import Mathlib.Tactic

/-! # Turntable address pairs with hidden orientation

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.3, p. 67. Vadhan uses lookup addresses determined by sampled hashes. This observation model records unordered pairs of addresses on two tracks. -/

namespace BlindCrossbankTurntablePeriodTest
open MathlibExt.InformationTheory.BlindCrossbankTurntablePeriod

example : view (fun i j ↦ (i-j:ℤ)) (fun _ _ ↦ 0) 1 2 = (-1,0) := by norm_num [view]

end BlindCrossbankTurntablePeriodTest
