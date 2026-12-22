/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.StickyAddressMultiplicityWindow
import Mathlib.Tactic

/-! # Sticky repeat levels with hidden address multiplicities

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.3, static bucket hashing, p. 67. Vadhan discusses static address buckets. The mixed copy-and-redraw observations and finite integer multiplicity window are derived here. -/

namespace StickyAddressMultiplicityWindowTest
open MathlibExt.Combinatorics.StickyAddressMultiplicityWindow

example : fits (3/8) (3/4) (2/3) 2 1 (1/4) := by norm_num [fits]

end StickyAddressMultiplicityWindowTest
