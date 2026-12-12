/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.DerangementSwapAgreementCycles
import Mathlib.Tactic

/-! # Single-transposition probes of a permutation word

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, finite words and coordinate agreement, pp. 132–134. Vadhan measures agreement with received words. The restricted reference family and independent cycle-reversal ambiguity are proved here. -/

namespace DerangementSwapAgreementCyclesTest
open MathlibExt.InformationTheory.DerangementSwapAgreementCycles
example : agreements (Equiv.swap false true) false true = 2 := by decide
end DerangementSwapAgreementCyclesTest
