/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.DecoyPaddedWitnessInventory
import Mathlib.Tactic

/-! # Uniform witness priority with guaranteed decoys

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.3, first witnesses for DNF counting, pp. 29–30. Vadhan orders witnesses when counting a union. The decoy experiment and the size-resolved inverse are proved here. -/

namespace DecoyPaddedWitnessInventoryTest
open MathlibExt.Probability.DecoyPaddedWitnessInventory
example : report (fun _ : Fin 1 ↦ 1/2) 2 = 1/6 := by norm_num [report,Fin.sum_univ_one]
end DecoyPaddedWitnessInventoryTest
