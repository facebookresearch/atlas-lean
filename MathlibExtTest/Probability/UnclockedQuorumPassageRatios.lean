/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.UnclockedQuorumPassageRatios
import Mathlib.Tactic

/-! # Unknown quorum and trial origin from first-passage increments

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.2.3, repeated majority decisions, pp. 22–23. Vadhan reduces decision error by repeated votes. The unclocked observation of first quorum passage and the geometric obstruction are derived here. -/

namespace UnclockedQuorumPassageRatiosTest
open MathlibExt.Probability.UnclockedQuorumPassageRatios

example : arrival 1 1 (1/2) 1 0=1/4 ∧ arrival 1 1 (1/2) 1 1=3/16 := by norm_num [arrival,Nat.choose]

end UnclockedQuorumPassageRatiosTest
