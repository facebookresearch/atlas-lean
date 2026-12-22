/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BlindExtremeOrientationInverse
import Mathlib.Tactic

/-! # Unlabeled maximum-or-minimum batch reports

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, independent finite samples, pp. 24–25. Vadhan uses independent numerical samples. The unknown extreme selector and the inversion from two batch sizes are proved here. -/

open MathlibExt.Probability.BlindExtremeOrientationInverse
namespace BlindExtremeOrientationInverseTest
example : report (1/2) (1/3) 2=1/3 := by norm_num [report]
end BlindExtremeOrientationInverseTest
