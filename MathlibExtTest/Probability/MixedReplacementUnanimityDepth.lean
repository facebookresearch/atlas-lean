/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MixedReplacementUnanimityDepth
import Mathlib.Tactic

/-! # Population calibration under uncertain replacement

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, independent sampling, pp. 24–25. Vadhan draws independent samples. The comparison with finite-population depletion and the exceptional balanced depth are proved here. -/

namespace MixedReplacementUnanimityDepthTest
open MathlibExt.Probability.MixedReplacementUnanimityDepth
example : (panel 6 (1/2) (1/4)).2.2.2=3/64 ∧
    (panel 10 (1/2) (9/20)).2.2.2≠3/64 := by norm_num [panel]
end MixedReplacementUnanimityDepthTest
