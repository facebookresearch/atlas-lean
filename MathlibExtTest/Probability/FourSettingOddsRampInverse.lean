/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.FourSettingOddsRampInverse
import Mathlib.Tactic

/-! # Calibration of a geometric odds intervention

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, estimating binary averages by independent sampling, pp. 24–25. Vadhan samples to estimate finite averages. The binary odds intervention, noisy levels and four-reading identification are proved here. -/

open MathlibExt.Probability.FourSettingOddsRampInverse
namespace FourSettingOddsRampInverseTest
example : rate (1/4) (3/4) 1 2 1=7/12 := by norm_num [rate]
end FourSettingOddsRampInverseTest
