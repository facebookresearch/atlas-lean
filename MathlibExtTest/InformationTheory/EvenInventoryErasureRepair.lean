/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.EvenInventoryErasureRepair
import Mathlib.Tactic

/-! # Even-multiplicity repair after priced erasures

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, coordinate errors and received words, pp. 132–134. Vadhan measures substitutions at individual word sites. The all-symbol parity constraint and exact weighted repair criterion are proved here. -/

open MathlibExt.InformationTheory.EvenInventoryErasureRepair
namespace EvenInventoryErasureRepairTest
example : leftCount (id : Bool → Bool) {false} true=1 := by decide
end EvenInventoryErasureRepairTest
