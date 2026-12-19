/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.FourReadProjectiveClock
import Mathlib.Tactic

/-! # Global affine clock units from local projective shapes

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §4.2, Theorem 4.17, p. 93. Vadhan studies walks producing ordered observations. The identifiability result for overlapping projective clock readings is local. -/

namespace FourReadProjectiveClockTest
open MathlibExt.InformationTheory.FourReadProjectiveClock

example : shape (fun i ↦ (i:ℝ)+1) 7 = 3/4 := by norm_num [shape]

end FourReadProjectiveClockTest
