/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.FiniteSampleRangePremium
import Mathlib.Tactic

/-! # Span gain from sampling distinct observations

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24. Vadhan samples independent uniform oracle inputs. The comparison of the two explicit gap sums is proved here; reading them as expected spans under two sampling schemes is not formalized. -/

open MathlibExt.Probability.FiniteSampleRangePremium
namespace FiniteSampleRangePremiumTest
-- Two distinct draws from three positions stay inside two of them with probability 1/3,
-- less than the independent-draw probability 4/9.
example : side 3 2 2=1/3 ∧ side 3 2 2<(2/3:ℝ)^2 := by norm_num [side]
end FiniteSampleRangePremiumTest
