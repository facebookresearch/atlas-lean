/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.TwoFrontierErasureExtrapolation
import Mathlib.Tactic

/-! # Two-sided extrapolation from surviving affine symbols

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Construction 5.14, p. 139. Vadhan uses polynomial evaluation words. The real noisy probe geometry and the two-frontier erasure-robust spacing theorem are derived here. -/

namespace TwoFrontierErasureExtrapolationTest
open MathlibExt.InformationTheory.TwoFrontierErasureExtrapolation

example : fee (-1/2) 0=5 := by norm_num [fee]

end TwoFrontierErasureExtrapolationTest
