/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.EntranceInspectionOddLag
import Mathlib.Tactic

/-! # Entrance and inspection survival as an escape-rate test

Source: Salil P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, Foundations and Trends in Theoretical Computer Science 7(1–3),
§4.2, Theorem 4.17, p. 93. Vadhan studies visits to a marked set along walks. Comparing two internal
starting protocols to detect uniform exit rates is local. -/

namespace EntranceInspectionOddLagTest
open Matrix MathlibExt.Probability.EntranceInspectionOddLag

example : total (diagonal ![(1/2 : ℝ),1/4]) 3 = 9/64 := by
  norm_num [total,diagonal_pow,diagonal_apply,Fin.sum_univ_succ]

end EntranceInspectionOddLagTest
