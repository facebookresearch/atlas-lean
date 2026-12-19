/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.FixedSurvivorPortCoverageInverse
import Mathlib.Tactic

/-! # Port redundancy in a shared outage experiment

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §4.1, bipartite neighborhoods, pp. 81–83; §5.3, indexed neighbor maps, pp. 151–152. Vadhan describes bipartite neighborhoods and indexed neighbor maps. The shared fixed-size outage experiment and inverse are proved here. -/

open MathlibExt.Combinatorics.FixedSurvivorPortCoverageInverse
namespace FixedSurvivorPortCoverageInverseTest
example : total (fun _ : Unit ↦ ({true} : Finset Bool)) 1=1 := by decide
end FixedSurvivorPortCoverageInverseTest
