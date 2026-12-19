/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.PooledSlotPriceTailInventory
import Mathlib.Tactic

/-! # Capacity-price measurements of finite load tails

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.3, storage at hash addresses, pp. 66–67; §3.6, Problem 3.6, pp. 75–76. Vadhan discusses hash addresses and frequency moments. The slot-price experiment and sharp inventory inversion are proved here. -/

open MathlibExt.Combinatorics.PooledSlotPriceTailInventory
namespace PooledSlotPriceTailInventoryTest
example : profit ({()} : Finset Unit) 2 (fun _ j ↦ if j=0 then 4 else 1) 2=2 := by
  norm_num [profit,Finset.sum_range_succ]
end PooledSlotPriceTailInventoryTest
