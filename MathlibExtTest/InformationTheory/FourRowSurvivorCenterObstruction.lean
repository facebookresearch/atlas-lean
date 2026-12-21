/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.FourRowSurvivorCenterObstruction
import Mathlib.Tactic

/-! # Competing survivor budgets for four split rows

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Definition 5.2, p. 133. Vadhan measures errors by Hamming distance. Here the center must be fixed before learning the number of surviving rows. -/

namespace FourRowSurvivorCenterObstructionTest
open MathlibExt.InformationTheory.FourRowSurvivorCenterObstruction

example : peak 1 1 (-1) = 1 ∧ peak (-1) (-1) 1 = 3 := by norm_num [peak]

end FourRowSurvivorCenterObstructionTest
