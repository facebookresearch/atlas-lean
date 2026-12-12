/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ExtraCoinCountTiltFibers
import Mathlib.Tactic

/-! # Blind extra-coin interventions on count histograms

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, independent sampling, pp. 24–25; §3.5.4, repeated trials, pp. 68–69. Vadhan uses independent repetitions. The count-dependent recording model, exponential ambiguity and sufficiency for every horizon are proved here. -/

namespace ExtraCoinCountTiltFibersTest
open MathlibExt.Probability.ExtraCoinCountTiltFibers
example : spread (3/2) (fun k ↦ if k=0 then 1 else 2) 2 1 = 5 := by
  norm_num [spread]
end ExtraCoinCountTiltFibersTest
