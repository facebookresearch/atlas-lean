/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ResetBudgetStationarityDefect
import Mathlib.Tactic

/-! # Restart budgets for a target stationary law

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, one-step walk evolution, pp. 35–36; §6.1.1, Definition 6.2 and Lemma 6.3, p. 169. Vadhan gives the matrix evolution of a finite walk and the variation distance formula. The inverse design of restart mass for a specified target is proved here. -/

open MathlibExt.Probability.ResetBudgetStationarityDefect
namespace ResetBudgetStationarityDefectTest
-- If both rows move to true, a fair target has excess incoming true mass at restart rate 1/4.
example : demand (fun _ : Bool ↦ 1/2) (fun _ j ↦ if j then 1 else 0) (1/4) true= -1/4 := by
  norm_num [demand,Fintype.sum_bool]
end ResetBudgetStationarityDefectTest
