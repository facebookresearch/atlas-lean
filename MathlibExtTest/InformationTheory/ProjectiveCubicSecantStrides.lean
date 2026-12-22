/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ProjectiveCubicSecantStrides
import Mathlib.Tactic

/-! # Cubic secant ratios at unknown stride

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Construction 5.14, p. 139. Vadhan describes polynomial evaluation words. The local secant-pair alignment and the four-versus-three calibration certificate are proved here. -/

namespace ProjectiveCubicSecantStridesTest
open MathlibExt.InformationTheory.ProjectiveCubicSecantStrides

example : scan 0 3 2 1=(6,10) := by norm_num [scan]

end ProjectiveCubicSecantStridesTest
