/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.ChainDeletionBillInverse
import Mathlib.Tactic

/-! # Recovering ordered chains by deleting keys

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.3, static hashing, pp. 66–67. Vadhan studies bucketed static lookup. Weight and relative-order reconstruction from named omission bills is proved here. -/

namespace ChainDeletionBillInverseTest
open MathlibExt.Combinatorics.ChainDeletionBillInverse
example : bill (fun i : Bool ↦ if i then 2 else 3)
    (fun i j ↦ if !i && j then 2 else 0) {false,true}=7 := by
  norm_num [bill,Finset.sum_insert,Finset.sum_singleton]
end ChainDeletionBillInverseTest
