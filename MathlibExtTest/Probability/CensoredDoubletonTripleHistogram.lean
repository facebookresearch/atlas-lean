/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.CensoredDoubletonTripleHistogram
import Mathlib.Tactic

/-! # Censored two-label supports of repeated draws

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.2.3, pp. 22–23. Vadhan repeats independent tests. The unordered support of three categorical draws and the positive endpoint-specific efficiencies are introduced here. -/

namespace CensoredDoubletonTripleHistogramTest
open MathlibExt.Probability.CensoredDoubletonTripleHistogram

example : cell (fun i : Bool ↦ if i then 1/3 else 2/3) (fun _ ↦ 1) false true = 1 := by norm_num [cell]

end CensoredDoubletonTripleHistogramTest
