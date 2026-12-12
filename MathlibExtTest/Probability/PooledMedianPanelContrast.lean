/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.PooledMedianPanelContrast
import Mathlib.Tactic

/-! # Contrasts between three-draw median panels

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, independent sampling, pp. 24–25; §3.5.4, repetition, pp. 68–69. Vadhan analyzes independent samples and repetition. The mixed-population median contrast, inversion and stability bound are proved here. -/

namespace PooledMedianPanelContrastTest
open MathlibExt.Probability.PooledMedianPanelContrast
example : panel (1/4) (3/4)-panel (3/4) (1/4) = -(5/16) := by norm_num [panel]
end PooledMedianPanelContrastTest
