/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BirthdayRepeatDepthOdds
import Mathlib.Tactic

/-! # How the first repeated label changes with depth

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, *Foundations and Trends in Theoretical Computer Science*, Vol. 7,
Nos. 1–3 (2011), 1–336, §6.2, p. 180. Vadhan uses a collision between two independent draws. Here
the collision follows a prefix of distinct labels and only its length is observed. -/

namespace BirthdayRepeatDepthOddsTest
open MathlibExt.Probability.BirthdayRepeatDepthOdds

example : weight [1,1] 3 2 0 = 9 ∧ weight [1,1] 3 2 1 = 36 := by
  norm_num [weight,layer]

end BirthdayRepeatDepthOddsTest
