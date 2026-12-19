/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.FairTieRaceMenuLadder
import Mathlib.Tactic

/-! # Selective three-way tie retention in repeated races

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.2.3, independent repetitions, pp. 22–23. Vadhan studies independent repetitions. The labelled tie winner and loss depending on the number of simultaneous successes are introduced here. -/

namespace FairTieTest
open MathlibExt.Probability.FairTieRaceMenuLadder

example : (weights (3/4) (1/2) (1/3) (1/4) (1/5)).2.1 = 1/2 ∧
    (weights (3/4) (1/2) (1/3) (1/4) (1/5)).2.2 = 61/120 := by norm_num [weights]

end FairTieTest
