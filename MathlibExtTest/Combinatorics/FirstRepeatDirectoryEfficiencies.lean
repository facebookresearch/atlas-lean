/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.FirstRepeatDirectoryEfficiencies
import Mathlib.Tactic

/-! # Early first-repeat bins with unknown reporting efficiencies

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.3, static bucket hashing, p. 67. Vadhan uses address collisions in a static directory. Population and efficiency calibration from the first repeated address is proved here. -/

namespace FirstRepeatDirectoryEfficienciesTest
open MathlibExt.Combinatorics.FirstRepeatDirectoryEfficiencies

example : bins 6 14 2 (1/2) = (1/30,1/15,1/20) := by norm_num [bins]

end FirstRepeatDirectoryEfficienciesTest
