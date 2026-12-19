/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.MedianSelectorPolynomialTwin
import Mathlib.Tactic

/-! # Polynomial words under majority selection

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Construction 5.14, p. 139. Vadhan encodes polynomial messages by evaluations. The biased selector and its median-versus-single calibration ambiguity are derived here. -/

namespace MedianSelectorPolynomialTwinTest
open MathlibExt.InformationTheory.MedianSelectorPolynomialTwin

example : panel (1/4) 2 4 = (3,3,21/8) := by norm_num [panel]

end MedianSelectorPolynomialTwinTest
