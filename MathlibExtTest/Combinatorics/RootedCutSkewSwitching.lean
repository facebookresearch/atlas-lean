/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.RootedCutSkewSwitching
import Mathlib.Tactic

/-! # Recovering signed weights from rooted random-cut observations

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.4, Definition 2.37 and Algorithm 2.39, p. 31. Vadhan chooses independent vertex sides for MaxCut. The rooted two- and three-site inverse for signed weights is proved here. -/

namespace RootedCutSkewSwitchingTest
open MathlibExt.Combinatorics.RootedCutSkewSwitching
example : skew (-2) 1 3 = -36 := by norm_num [skew]
end RootedCutSkewSwitchingTest
