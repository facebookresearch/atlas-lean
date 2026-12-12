/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.UnsignedPairEventDiscrepancy
import Mathlib.Tactic

/-! # Unsigned discrepancies on two-label tests

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.1, statistical difference measured by events, p. 169. Vadhan defines statistical difference using event probabilities. The inverse with observations restricted to pairs and the exceptional size are proved here. -/

open MathlibExt.Probability.UnsignedPairEventDiscrepancy
namespace UnsignedPairEventDiscrepancyTest
example : gap (fun i : Bool ↦ if i then 1/3 else -(1/4)) false true=1/12 := by
  norm_num [gap]
end UnsignedPairEventDiscrepancyTest
