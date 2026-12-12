/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.DiscretePriorityNeighborMinima
import Mathlib.Tactic

/-! # Joint strict minima of neighboring priority tests

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §4.5, Problem 4.2(1), p. 122. Vadhan asks for a spectral upper bound on independence number. The random-priority construction, including ties and overlapping neighborhoods, and its pair counts are proved here. -/

open MathlibExt.Combinatorics.DiscretePriorityNeighborMinima
namespace DiscretePriorityNeighborMinimaTest
-- Two adjacent tied vertices are both rejected; for unequal priorities only the lower one wins.
private def N (b : Bool) : Finset Bool := {!b}
example : ¬chosen N (fun _ ↦ (0 : Fin 2)) true ∧
    chosen N (fun b ↦ if b then (0 : Fin 2) else 1) true := by
  decide +kernel
end DiscretePriorityNeighborMinimaTest
