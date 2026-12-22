/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.IntervalProposalTilingSupport
import Mathlib.Tactic

/-! # Exact interval sampling and supported tilings

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.3, sampling a union through its component sets, pp. 29–30. Vadhan samples from a tagged union of clauses. The endpoint conservation criterion and positive-support tilings for interval proposals are proved here. -/

open MathlibExt.Probability.IntervalProposalTilingSupport
namespace IntervalProposalTilingSupportTest
-- The meeting point belongs only to the interval starting there.
example : mass (fun i : Bool ↦ if i then 1 else 0) (fun i ↦ if i then 2 else 1)
    (fun _ ↦ 1/2) 1 = 1/2 := by norm_num [mass,Fintype.sum_bool]
end IntervalProposalTilingSupportTest
