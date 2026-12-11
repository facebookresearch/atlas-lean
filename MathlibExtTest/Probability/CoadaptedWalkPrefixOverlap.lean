/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.CoadaptedWalkPrefixOverlap
import Mathlib.Tactic

/-! # Whole-prefix agreement of locally coupled walks

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, Definition 2.48 and transition rows, pp. 35–36; §6.1.1, Definition 6.2, p. 169. Vadhan defines finite walks and statistical difference. The optimization here is among stepwise row couplings, not unrestricted couplings of completed paths. -/

open MathlibExt.Probability.CoadaptedWalkPrefixOverlap Finset
namespace CoadaptedWalkPrefixOverlapTest
-- If agreement survives each step only by both walks going to false with mass one half,
-- the probability of surviving three steps is one eighth, not the one-step overlap.
private noncomputable def D (_ j : Bool) : ℝ := if j then 0 else 1/2
example : survive [D,D,D] true = 1/8 := by norm_num [survive,D,Fintype.sum_bool]
end CoadaptedWalkPrefixOverlapTest
