/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.DyadicJitterDispersionWord
import Mathlib.Tactic

/-! # Two-span dispersion of polynomial evaluations

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Construction 5.14, p. 139. Vadhan encodes by polynomial evaluations over finite fields. The real-address jitter and variance-only inverse are derived here. -/

namespace DyadicJitterDispersionWordTest
open MathlibExt.InformationTheory.DyadicJitterDispersionWord Polynomial

example : dispersion (X^3) 2 7 0 = 263 := by norm_num [dispersion]

end DyadicJitterDispersionWordTest
