/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.RemovedTranslateGapFibers
import Mathlib.Tactic

/-! # Spacing ambiguities of a translate-deletion experiment

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.3, covering by translates, p. 57. Vadhan covers a seed space with translates. The cyclic interval withdrawal experiment and its ambiguity are derived here. -/

namespace RemovedTranslateGapFibersTest
open MathlibExt.Combinatorics.RemovedTranslateGapFibers
example : loss 3 7 4=3 ∧ loss 3 7 9=1 ∧ loss 3 7 10=0 := by decide
end RemovedTranslateGapFibersTest
