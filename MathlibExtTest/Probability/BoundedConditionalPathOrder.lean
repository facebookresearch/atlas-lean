/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BoundedConditionalPathOrder
import Mathlib.Tactic

/-! # Sharp clipped bounds for approximate conditional choices

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.4, the method of conditional expectations, pp. 59–60. Vadhan follows a path using conditional averages. The exact root envelope for bounded leaf rewards and the tolerance interchange are proved here. -/

open MathlibExt.Probability.BoundedConditionalPathOrder
namespace BoundedConditionalPathOrderTest
example : lift (1/4) (7/8)=15/16 := by norm_num [lift]
end BoundedConditionalPathOrderTest
