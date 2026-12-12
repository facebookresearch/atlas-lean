/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.DualRadiusCoefficientPeeling
import Mathlib.Tactic

/-! # Two-radius coefficient autocorrelation scans

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Construction 5.14, p. 139. Vadhan uses polynomials as messages. The two weighted correlation measurements and signed-coefficient inverse are derived here. -/

namespace DualRadiusCoefficientPeelingTest
open MathlibExt.InformationTheory.DualRadiusCoefficientPeeling

example : scan 2 1 2 (fun i ↦ (i:ℝ)+1) = 14 := by norm_num [scan,Finset.sum_range_succ]

end DualRadiusCoefficientPeelingTest
