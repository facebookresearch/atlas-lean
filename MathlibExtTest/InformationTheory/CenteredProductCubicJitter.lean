/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.CenteredProductCubicJitter
import Mathlib.Tactic

/-! # Blind jitter in paired cubic evaluations

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Construction 5.14, p. 139. Vadhan defines words using polynomial evaluations over finite fields. The real centered-product readout and finite cubic-word inverse are derived here. -/

namespace CenteredProductCubicJitterTest
open MathlibExt.InformationTheory.CenteredProductCubicJitter

example : pulse 1 0 0 1 1 1 3=12 := by norm_num [pulse]

end CenteredProductCubicJitterTest
