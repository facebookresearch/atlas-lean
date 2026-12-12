/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BlindFallbackHorizonInverse
import Mathlib.Tactic

/-! # Bounded rejection scans with an unknown fallback law

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, independent sampling, pp. 24–25; §2.3.3, rejection of witness pairs, pp. 29–30. Vadhan samples independent proposals and tests witnesses. The blind finite-horizon inverse and separation of accepted and rejected masses are derived here. -/

namespace BlindFallbackHorizonInverseTest
open MathlibExt.Probability.BlindFallbackHorizonInverse
example : output (fun _ : Unit ↦ 1/4) (fun _ ↦ 1/3) (1/2) 2 () = 9/16 := by
  norm_num [output]
end BlindFallbackHorizonInverseTest
