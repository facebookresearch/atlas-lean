/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.PairDeletionUniqueNeighborSpectra
import Mathlib.Tactic

/-! # Mixed unique-neighbor deletion scans

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §4.5, Problem 4.10(1), p. 126. Vadhan asks about neighbors incident only once to a left set. The two-site intervention and its two-weight separation of support masses are derived here. -/

namespace PairDeletionUniqueNeighborSpectraTest
open MathlibExt.Combinatorics.PairDeletionUniqueNeighborSpectra

example : meter (fun _ : Unit ↦ 3) (fun _ ↦ true) (fun _ ↦ true) (fun _ ↦ 2) 2 true true=16 := by
  norm_num [meter]

end PairDeletionUniqueNeighborSpectraTest
