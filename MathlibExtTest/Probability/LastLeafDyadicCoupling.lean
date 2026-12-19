/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.LastLeafDyadicCoupling
import Mathlib.Tactic

/-! # Coupling at the last two sampler leaves

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.5, Problem 2.2, p. 41. Vadhan asks how sampling a uniform integer compares with reading random bits. Here one bit-reading schedule serves two requested output events. -/

namespace LastLeafDyadicCouplingTest
open MathlibExt.Probability.LastLeafDyadicCoupling

example : digits [true,false,true] = 5 ∧ digits [false,true,true] = 6 ∧
    digits (List.zipWith (· && ·) [true,false,true] [false,true,true]) = 4 := by decide

end LastLeafDyadicCouplingTest
