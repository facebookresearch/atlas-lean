/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.BurstErasureTollInventory
import Mathlib.Tactic

/-! # Gap inventory from optimal burst erasure prices

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, finite words and corruptions, pp. 132–134. Vadhan measures the fraction of coordinates where words disagree. This charged burst-erasure model and the gap inverse are derived here. -/

namespace BurstErasureTollInventoryTest
open MathlibExt.InformationTheory.BurstErasureTollInventory
example : optimum 2 [0,3,8]=10 ∧ optimum 3 [0,3,8]=13 := by decide
end BurstErasureTollInventoryTest
