/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MatchedReturnTrafficCompletion
import Mathlib.Tactic

/-! # Completing matched traffic to minimize immediate returns

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, finite walks, pp. 35–37; §4.5, Problem 4.4, return probabilities, p. 123. Vadhan studies even-time walk returns. The constrained reversible completion and its quantitative optimality certificate are proved here. -/

namespace MatchedReturnTrafficCompletionTest
open MathlibExt.Probability.MatchedReturnTrafficCompletion
example : bill (1/2) (1/2) (1/4) (1/4) (1/8)=1/8 ∧
    bill (1/2) (1/2) (1/4) (1/4) 0=1/4 := by norm_num [bill]
end MatchedReturnTrafficCompletionTest
