/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.PriorityScanNominationInverse
import Mathlib.Tactic

/-! # Identification from the first nominee in random priority order

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.2.2–2.2.3, one-sided tests and repeated trials, pp. 19–23. Vadhan discusses one-sided tests and independent repeated trials. The priority winner observation and its quantitative parameter inverse are proved here. -/

open MathlibExt.Probability.PriorityScanNominationInverse
namespace PriorityScanNominationInverseTest
-- A second nominee is reported only if the first test fails.
example : hit ({true} : Finset Bool) (fun _ ↦ 1/2) [false,true] = 1/4 := by norm_num [hit]
end PriorityScanNominationInverseTest
