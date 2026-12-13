/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.FiniteMajorityCascadeInversion
import Mathlib.Tactic

/-! # Finite terminal-read inversion for noisy majority cascades

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.2.3, independent repetition and voting, pp. 22–23. Vadhan describes independent repetition and majority decisions. The ordered finite-depth inverse with unknown stage reliabilities is derived here. -/

namespace FiniteMajorityCascadeInversionTest
open MathlibExt.Probability.FiniteMajorityCascadeInversion

example : (cascade [1/2,1]).eval 1=1/2 := by norm_num [cascade]

end FiniteMajorityCascadeInversionTest
