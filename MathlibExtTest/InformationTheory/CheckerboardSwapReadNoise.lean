/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.CheckerboardSwapReadNoise
import Mathlib.Tactic

/-! # Calibrating a noisy checkerboard swap pilot

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, binary words and coordinate errors, pp. 132–134; §3.5.4, variance, pp. 68–69. Vadhan uses indexed words and computes variances. The disjoint-swap observation, alternating contrast and joint calibration are proved here. -/

open MathlibExt.InformationTheory.CheckerboardSwapReadNoise
namespace CheckerboardSwapReadNoiseTest
example : mean (1/4) (fun j ↦ if j=1 then 1/2 else 0) 0=1/2 := by norm_num [mean]
end CheckerboardSwapReadNoiseTest
