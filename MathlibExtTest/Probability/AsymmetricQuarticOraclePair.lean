/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.AsymmetricQuarticOraclePair
import Mathlib.Tactic

/-! # Two oracle probes balancing two moment errors

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, Computational Problem 2.23, p. 24. Vadhan poses uniform oracle averaging. The continuous polynomial model and its asymmetric minimax design are derived here. -/

namespace AsymmetricQuarticOraclePairTest
open MathlibExt.Probability.AsymmetricQuarticOraclePair

example : bias (1/3) 1 (3/4) 1 0=2/9 := by norm_num [bias]

end AsymmetricQuarticOraclePairTest
