/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.SecondDrawTiltRankCrossings
import Mathlib.Tactic

/-! # Runner-up probabilities of successive distinct lookups

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.3, p. 67. Vadhan discusses lookup of stored keys. This model compares the second selected key after tilting the first-pass weight of one distinguished address. -/

namespace SecondDrawTiltRankCrossingsTest
open MathlibExt.Probability.SecondDrawTiltRankCrossings

example : (tickets (fun _ : Fin 3 ↦ 1/3) 0 3).1 < (tickets (fun _ : Fin 3 ↦ 1/3) 0 3).2 := by
  norm_num [tickets, Fin.sum_univ_succ]

end SecondDrawTiltRankCrossingsTest
