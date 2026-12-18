/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.OrderRobustQuadraticBitFixing
import Mathlib.Tactic

/-! # Uniform robustness of greedy conditional sign choices

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.4, bitwise conditional expectations, pp. 59–60; §2.3.4, cut scores, pp. 31–32. Vadhan fixes choices using conditional expectations. The sharp all-orders error test for quadratic sign objectives is derived here. -/

namespace OrderRobustQuadraticBitFixingTest
open MathlibExt.Combinatorics.OrderRobustQuadraticBitFixing
example : field (fun _ : Bool ↦ 2) (fun _ ↦ 1) (fun _ _ ↦ -3) {false} true= -1 := by
  norm_num [field]
end OrderRobustQuadraticBitFixingTest
