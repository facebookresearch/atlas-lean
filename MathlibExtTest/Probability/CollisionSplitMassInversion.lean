/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.CollisionSplitMassInversion
import Mathlib.Tactic

/-! # Anonymous atom-split identification by collision decrements

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §4.1.1, Definition 4.7 and Lemma 4.8, p. 85; §6.1.2, Definition 6.7, p. 171. Vadhan defines pair collision probability and collision entropy. The inverse problem from simultaneous pair and triple decrements is proved here. -/

open MathlibExt.Probability.CollisionSplitMassInversion
namespace CollisionSplitMassInversionTest
-- Splitting one half into two quarters gives unequal pair and triple decrements.
example : loss 2 (1/4) (1/4)=1/8 ∧ loss 3 (1/4) (1/4)=3/32 := by norm_num [loss]
end CollisionSplitMassInversionTest
