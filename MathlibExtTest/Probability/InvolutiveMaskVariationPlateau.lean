/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.InvolutiveMaskVariationPlateau
import Mathlib.Tactic

/-! # Variation plateaus under a hidden involution

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.3, random translations, pp. 57–58; §6.1.1, statistical difference, p. 169. Vadhan translates sets and compares event masses. The random involution channel and the entire minimizing plateau are proved here. -/

namespace InvolutiveMaskVariationPlateauTest
open MathlibExt.Probability.InvolutiveMaskVariationPlateau
example : masked (Equiv.swap false true) (fun i ↦ if i then 1/4 else -(1/8)) (1/2)=1/16 := by
  norm_num [masked,Fintype.sum_bool]
end InvolutiveMaskVariationPlateauTest
