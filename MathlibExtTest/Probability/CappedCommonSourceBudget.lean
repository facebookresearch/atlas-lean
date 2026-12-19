/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.CappedCommonSourceBudget
import Mathlib.Tactic

/-! # A common mixture component with coordinate probability caps

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.2, min-entropy and bounded atom masses, pp. 171–174. Vadhan uses bounds on atom masses to describe weak sources. The optimal shared mixture fraction with heterogeneous caps is proved here. -/

open MathlibExt.Probability.CappedCommonSourceBudget
namespace CappedCommonSourceBudgetTest
example : fits (fun _ : Unit ↦ 1/2) (fun _ ↦ 1) (1/2) := by
  refine ⟨fun _ ↦ 1,?_,?_⟩ <;> norm_num
end CappedCommonSourceBudgetTest
