/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.RunBudgetMaskedAverage
import Mathlib.Tactic

/-! # Missing positive totals at a global run budget

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, Computational Problem 2.23, p. 24. Vadhan formulates average estimation from an oracle. The masked binary completion interval at fixed run count is derived here. -/

namespace RunBudgetMaskedAverageTest
open MathlibExt.Probability.RunBudgetMaskedAverage

example : (∃ g≤3,layout 5 g 5 13) ∧ ¬ (∃ g≤3,layout 5 g 5 14) := by
  simp only [MathlibExt.Probability.RunBudgetMaskedAverage.spectrum]; decide

end RunBudgetMaskedAverageTest
