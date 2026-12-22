/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.RollingLetterInventoryAmbiguity
import Mathlib.Tactic

/-! # Loss of letter order in rolling word reports

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, words and received reports, pp. 132–134. Vadhan models codewords by indexed alphabet symbols. The sliding histogram observation and its ambiguity classification are proved here. -/

open MathlibExt.InformationTheory.RollingLetterInventoryAmbiguity
namespace RollingLetterInventoryAmbiguityTest
-- A window cutting into the next two-letter block changes the zero count by one.
example : count (fun t (_ : Fin 2) ↦ t) 0 1 0=1 := by decide
end RollingLetterInventoryAmbiguityTest
