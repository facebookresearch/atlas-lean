/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.CrossLawLabelSwapContrasts
import Mathlib.Tactic

/-! # Label-swap collision contrasts for two sources

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.3, equality of hash addresses, pp. 66–67; §6.2.1, collisions, pp. 179–180. Vadhan uses equality events to study collisions. The relabeling intervention and coupled reconstruction of two profiles are proved here. -/

namespace CrossLawLabelSwapContrastsTest
open MathlibExt.Probability.CrossLawLabelSwapContrasts
example : loss (fun i : Bool ↦ if i then 3/4 else 1/4)
    (fun i : Bool ↦ if i then 2/3 else 1/3) false true = 1/6 := by
  norm_num [loss,Fintype.sum_bool]
end CrossLawLabelSwapContrastsTest
