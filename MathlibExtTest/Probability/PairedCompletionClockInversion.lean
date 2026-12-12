/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.PairedCompletionClockInversion
import Mathlib.Tactic

/-! # Inversion of two dependent completion clocks

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.2.2–2.2.3, one-sided trials and repetition, pp. 19–23. Vadhan discusses repeated one-sided trials. The joint completion observation and its three-horizon inversion are proved here. -/

open MathlibExt.Probability.PairedCompletionClockInversion
namespace PairedCompletionClockInversionTest
-- Fair independent flags have both been observed after two trials with probability 9/16.
example : doneBy (1/2) (1/2) (1/4) 2=9/16 := by norm_num [doneBy]
end PairedCompletionClockInversionTest
