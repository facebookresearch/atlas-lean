/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MidpointVisibilityDiagonalChecksum
import Mathlib.Tactic

/-! # Biased midpoint bridges and a diagonal checksum

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, walk transitions, p. 36. Vadhan describes walk steps by a stochastic matrix. Unknown midpoint visibility and the diagonal-ratio certificate are derived here. -/

namespace MidpointVisibilityDiagonalChecksumTest
open MathlibExt.Probability.MidpointVisibilityDiagonalChecksum

example : middle (fun i j : Bool ↦ if i=j then 3/4 else 1/4)
    (fun i ↦ if i then 3 else 1) false false true = 1/4 := by
  norm_num [middle,Fintype.sum_bool]

end MidpointVisibilityDiagonalChecksumTest
