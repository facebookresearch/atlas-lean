/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.OffdiagonalBoostedAddressMatching
import Mathlib.Tactic

/-! # Blind self-pairs in a reinforced matching table

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.3, p. 67. Vadhan uses hash addresses for lookup. The reinforced permutation and separately attenuated address banks are introduced here. -/

namespace OffdiagonalBoostedAddressMatchingTest
open MathlibExt.Probability.OffdiagonalBoostedAddressMatching

example : reading (Equiv.refl Bool) (fun _ ↦ 1) (fun _ ↦ -1) (fun _ ↦ 2) true true = 2 ∧
    reading (Equiv.refl Bool) (fun _ ↦ 1) (fun _ ↦ -1) (fun _ ↦ 2) true false = 0 := by
  norm_num [reading]

end OffdiagonalBoostedAddressMatchingTest
