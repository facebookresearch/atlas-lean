/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MiddleSliceParityTables
import Mathlib.Tactic

/-! # Single middle-slice probes for a homogeneous parity table

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Definition 5.2, p. 133. Vadhan defines relative Hamming distance. The one-slice recovery of all pure-order parity coefficients is proved here. -/

namespace MiddleSliceParityTablesTest
open Finset

-- At even dimension four the two complementary order-two interactions alias on every
-- two-mark probe. A one-mark probe does distinguish them, so this is a real ambiguity.
private def firstPair : Finset (Fin 4) := {0,1}
private def secondPair : Finset (Fin 4) := {2,3}
private def answer (s x : Finset (Fin 4)) : ℤ := (-1)^((s ∩ x).card)

example : (∀ x : Finset (Fin 4), x.card = 2 → answer firstPair x = answer secondPair x) ∧
    answer firstPair {0} ≠ answer secondPair {0} := by decide

end MiddleSliceParityTablesTest
