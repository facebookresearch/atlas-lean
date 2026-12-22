/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.WalkLastDepartureRouting
import Mathlib.Tactic

/-! # Last-departure routes of a finite walk

Source: Salil P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, §2.4.2, Definition 2.48, p. 35, for walks on digraphs and the
hitting time. The cited page does not contain the last-occurrence clock, the routing table or the
routing theorem; they are defined and proved here. This pathwise routing certificate uses the
completed trace, not a probability law for random spanning trees. -/

open MathlibExt.Probability.WalkLastDepartureRouting
namespace WalkLastDepartureRoutingTest
-- The trace 0,1,0,2 discards the first departure from zero. The retained route from
-- vertex one is 1,0,2, not a cycle through the old successor of zero.
private def path : ℕ → ℕ | 1 => 1 | 3 => 2 | _ => 0
example : clock path 3 0=2 ∧ next path 3 1=0 ∧ next path 3 0=2 := by decide +kernel
end WalkLastDepartureRoutingTest
