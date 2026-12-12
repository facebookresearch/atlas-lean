/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ComplementBlindHammingStar
import Mathlib.Tactic

/-! # Complement-blind agreement probes with one anchor

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, indexed Hamming agreement, pp. 132–134. Vadhan measures the fraction of coordinates agreeing with a reference. The unoriented probe inverse is derived here using integer signed agreement. -/

namespace ComplementBlindHammingStarTest
open MathlibExt.InformationTheory.ComplementBlindHammingStar
example : score (fun i : Bool ↦ if i then (1:ℤ) else -1) {true} = 4 := by
  norm_num [score,Fintype.sum_bool]
end ComplementBlindHammingStarTest
