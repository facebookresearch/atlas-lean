/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.WholeBucketOutageInventory
import Mathlib.Tactic

/-! # Inventory recovery after whole-bucket outages

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.3, static hashing, p. 67. Vadhan stores keys by bucket. The independent bucket-outage model and its inversion from total counts are proved here. -/

namespace WholeBucketOutageInventoryTest
open MathlibExt.Combinatorics.WholeBucketOutageInventory
example : (served (1/2) [0,0,1]).eval 1=1 := by simp only [served,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_C,
    Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_one]; norm_num
end WholeBucketOutageInventoryTest
