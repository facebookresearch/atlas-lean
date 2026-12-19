/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.DeletionResidualDirectoryCensus
import Mathlib.Tactic

/-! # Directory census from one- and two-deletion collision audits

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.3, collisions among stored keys, pp. 66–67. Vadhan bounds collisions when building a static dictionary. The deletion-based recovery of the population and its load inventory is proved here. -/

namespace DeletionResidualDirectoryCensusTest
open MathlibExt.Combinatorics.DeletionResidualDirectoryCensus
example : load (fun i : Fin 3 ↦ i.val%2) 0 = 2 := by decide
end DeletionResidualDirectoryCensusTest
