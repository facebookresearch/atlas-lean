/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BudgetedSelectiveSeedRevelation
import Mathlib.Tactic

/-! # Selective disclosure of a binary output seed

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.1, statistical distance, p. 169; §6.1–6.2, strong extraction, pp. 178–180. Vadhan retains the full seed in strong extraction. The selective tag, two packing problems and sharp full-accuracy cost are proved here. -/

namespace BudgetedSelectiveSeedRevelationTest
open MathlibExt.Probability.BudgetedSelectiveSeedRevelation
example : distance (fun b : Bool ↦ if b then 1/4 else -1/4) ∅ = 0 := by
  norm_num [distance,Fintype.sum_bool]
end BudgetedSelectiveSeedRevelationTest
