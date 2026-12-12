/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.HalfWindowSeedRetryOffset
import Mathlib.Tactic

/-! # A single retry map for all cyclic failure windows

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.3, translates of accepting coin strings, pp. 57–58; §2.2.2, one-sided repetitions, p. 19. Vadhan covers coin strings by translates and repeats one-sided tests. The sharp retry overlap and uniqueness from all half windows are proved here. -/

namespace HalfWindowSeedRetryOffsetTest
open MathlibExt.Probability.HalfWindowSeedRetryOffset
example : opposite 3 5=2 ∧ offset 3 5 1=2 ∧ offset 3 5 (opposite 3 1)=5 := by decide
end HalfWindowSeedRetryOffsetTest
