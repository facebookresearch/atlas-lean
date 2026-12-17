/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.RackFaultDirectoryHallPrice
import Mathlib.Tactic

/-! # Robust allocation under bankwise address loss

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.3, static hash addressing, p. 67. Vadhan discusses assigning keys to table addresses without collisions. Eligibility lists, separate rack faults and the exact recourse capacity are derived here. -/

namespace RackFaultDirectoryHallPriceTest
open MathlibExt.Combinatorics.RackFaultDirectoryHallPrice

example : fits (fun _ : Unit ↦ ({true}:Finset Bool)) (fun _ ↦ (∅:Finset Bool)) ∅ ∅ 1 := by
  exact ⟨fun _ ↦ (Sum.inl true,0),fun _ _ _ ↦ Subsingleton.elim ..,by simp⟩

end RackFaultDirectoryHallPriceTest
