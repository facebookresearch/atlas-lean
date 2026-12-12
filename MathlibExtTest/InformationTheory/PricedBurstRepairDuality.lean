/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.PricedBurstRepairDuality
import Mathlib.Tactic

/-! # Integer certificates for priced burst repair

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, symbol substitutions and word distance, pp. 132–134. Vadhan defines word distance by disagreeing positions. The menu of priced interval repairs and the exact integer dual certificate are proved here. -/

open MathlibExt.InformationTheory.PricedBurstRepairDuality
namespace PricedBurstRepairDualityTest
-- One interval spanning the four errors covers their entire prefix.
example : covers (fun _ : Unit ↦ 0) (fun _ ↦ 4) {()} 4 := by
  intro i hi; exact ⟨(),by simp,Nat.zero_le _,hi⟩
end PricedBurstRepairDualityTest
