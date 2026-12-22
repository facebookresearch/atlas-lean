/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.SkippedTrialPersistenceInverse
import Mathlib.Tactic

/-! # Latent miss moments with intermittent seed refresh

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.4, repeated tests and sampling, pp. 68–71. Vadhan compares independent and limited-independence repetition. The retain-or-refresh model and its gap-assisted moment inverse are proved here. -/

namespace SkippedTrialPersistenceInverseTest
open MathlibExt.Probability.SkippedTrialPersistenceInverse
example (m : ℕ → ℝ) (h : m 0=1/2) (v : m 1=1/3) : streak (1/2) m 1=7/24 := by
  rw [(initial _ _).2,h,v]; norm_num
end SkippedTrialPersistenceInverseTest
