/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.ErasedClockPhaseObstruction
import Mathlib.Tactic

/-! # Clock parity hidden by a missing read

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §4.2, Theorem 4.17, p. 93. Vadhan discusses ordered visits on a graph walk. The overlap and erasure comparison on one deterministic tape is local. -/

namespace ErasedClockPhaseObstructionTest
open MathlibExt.Combinatorics.ErasedClockPhaseObstruction

example (x : ℕ → Bool) : window x 3 4 (2 : Fin 3) = x 6 := rfl

end ErasedClockPhaseObstructionTest
