/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.UnanimityFloorCopyFibers
import Mathlib.Tactic

/-! # Unanimity under copying and additive label offsets

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, independent sampling, pp. 24–25; §3.5.4, repetition, pp. 68–69. Vadhan analyzes independent repetitions. The copy mixture, floors and horizon-invariant parameter region are proved here. -/

namespace UnanimityFloorCopyFibersTest
open MathlibExt.Probability.UnanimityFloorCopyFibers
example : readout 1 (1/2) (2/3) (1/12) 2=1/3 := by norm_num [readout]
end UnanimityFloorCopyFibersTest
