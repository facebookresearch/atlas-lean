/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.PrefixSkewBlindForkCensus
import Mathlib.Tactic

/-! # Hidden branch means behind prefix variance and skew

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.4, method of conditional expectations, pp. 59–60. Vadhan conditions a payoff on successive random bits. The conditional-moment audit of a prefix tree and its ambiguity count are derived here. -/

namespace PrefixSkewBlindForkCensusTest
open MathlibExt.Probability.PrefixSkewBlindForkCensus

example : moments (.fork 2 .tip .tip)=(4,0) ∧ blind (.fork 2 .tip .tip)=1 := by
  norm_num [moments,blind]

end PrefixSkewBlindForkCensusTest
