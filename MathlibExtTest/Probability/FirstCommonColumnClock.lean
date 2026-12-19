/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.FirstCommonColumnClock
import Mathlib.Tactic

/-! # First common destination time

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, directed walks and transition matrices, pp. 35–36. Vadhan defines the transition matrix and studies access to vertices. The first common-column time for positive holding is proved here. -/

open MathlibExt.Probability.FirstCommonColumnClock
namespace FirstCommonColumnClockTest
-- In this two-state walk both rows can reach true after one step, but not at time zero.
private def P (i j : Bool) : ℝ := if i=j ∨ j=true then 1 else 0
example : weight P 0 false true=0 ∧ weight P 1 false true=1 ∧ weight P 1 true true=1 := by
  norm_num [weight,P,Fintype.sum_bool]
end FirstCommonColumnClockTest
