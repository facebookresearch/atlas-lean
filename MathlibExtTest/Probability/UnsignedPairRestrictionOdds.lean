/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.UnsignedPairRestrictionOdds
import Mathlib.Tactic

/-! # Unsigned bias after restriction to a pair of labels

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, finite sampling, pp. 24–25; §6.1.1, statistical difference, p. 169. Vadhan compares laws by event probabilities. The pair-conditioned readouts, reciprocal ambiguity and third-label calibration are proved here. -/

namespace UnsignedPairRestrictionOddsTest
open MathlibExt.Probability.UnsignedPairRestrictionOdds
example : bias (1/3) (1/6)=bias 3 6 ∧ bias (1/3) (1/6)=1/3 := by norm_num [bias]
end UnsignedPairRestrictionOddsTest
