/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.PuncturedBracketWordShears
import Mathlib.Tactic

/-! # Oriented-area probes on folded word windows

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.2.4, Construction 5.23, p. 148. Vadhan groups evaluations into folded symbols. The signed area scanner on a two-channel real word and the missing-probe experiment are introduced here. -/

namespace PuncturedBracketWordShearsTest
open MathlibExt.InformationTheory.PuncturedBracketWordShears

example : area (1,2) (3,4) = -2 ∧ area (3,4) (1,2) = 2 := by norm_num [area]

end PuncturedBracketWordShearsTest
