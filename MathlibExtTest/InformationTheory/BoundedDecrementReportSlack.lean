/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.BoundedDecrementReportSlack
import Mathlib.Tactic

/-! # Slack counts for limited-magnitude decrement errors

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1.1, Definition 5.2 and Proposition 5.5, pp. 133–134. Vadhan defines Hamming substitutions and compares received neighborhoods. Here symbols are nonnegative integers, and both coordinatewise and total decrement bounds matter; binary supports alone do not encode the channel. -/

open MathlibExt.InformationTheory.BoundedDecrementReportSlack Finset
namespace BoundedDecrementReportSlackTest
-- For shared slack capacities 1 and 2, a total budget of two permits five vectors:
-- (0,0),(0,1),(0,2),(1,0),(1,1). The arrangement (1,2) exceeds the budget.
example : allocations [1,2] 2=5 := by decide +kernel
end BoundedDecrementReportSlackTest
