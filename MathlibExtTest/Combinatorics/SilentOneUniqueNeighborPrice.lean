/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SilentOneUniqueNeighborPrice
import Mathlib.Tactic

/-! # Missing one-silent-key isolation panel

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §4.5, Problem 4.10(1), p. 126. Vadhan counts unique neighbors of selected keys. We ask exactly which integer changes remain hidden by the loss of one nonfull activation. -/

namespace SilentOneUniqueNeighborPriceTest
open MathlibExt.Combinatorics.SilentOneUniqueNeighborPrice

example : hits (fun _ : Finset Bool ↦ (1 : ℤ)) Finset.univ = 2 := by
  decide +kernel

end SilentOneUniqueNeighborPriceTest
