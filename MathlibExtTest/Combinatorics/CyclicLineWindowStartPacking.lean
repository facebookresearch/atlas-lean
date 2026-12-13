/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.CyclicLineWindowStartPacking
import Mathlib.Tactic

/-! # Cyclic entry phases that produce an entire design block

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.4, Definition 3.29, p. 71. Vadhan describes samplers emitting lists of positions. The restriction on complete blocks in sliding windows on a cyclic schedule is studied here. -/

namespace CyclicLineWindowStartPackingTest
open MathlibExt.Combinatorics.CyclicLineWindowStartPacking

example : win 3 (6 : Fin 7) = {6,0,1} := by decide

end CyclicLineWindowStartPackingTest
