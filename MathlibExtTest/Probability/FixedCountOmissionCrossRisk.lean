/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.FixedCountOmissionCrossRisk
import Mathlib.Tactic

/-! # Pair errors in fixed-size missing-mass estimation

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, iid finite oracle samples, p. 24; §3.5.4, sample second moments, pp. 68–69. Vadhan samples independently and discusses second-moment estimates. The omitted-label estimator and its fixed-count pair-interaction formula are proved here. -/

open MathlibExt.Probability.FixedCountOmissionCrossRisk
namespace FixedCountOmissionCrossRiskTest
-- With two draws the two possible orders contribute to the one-one count.
example : mass (1/4) (1/2) 2 1 1=1/4 := by norm_num [mass]
end FixedCountOmissionCrossRiskTest
