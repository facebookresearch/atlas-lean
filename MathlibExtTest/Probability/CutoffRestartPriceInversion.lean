/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.CutoffRestartPriceInversion
import Mathlib.Tactic

/-! # Survival probabilities from fixed-cutoff restart prices

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.2.2, expected running time, pp. 19–21; §2.2.3, independent repetitions, pp. 22–23. Vadhan discusses randomized running times and independent repetitions. The pricing inverse and its finite-cutoff feasibility criterion are proved here. -/

open MathlibExt.Probability.CutoffRestartPriceInversion
namespace CutoffRestartPriceInversionTest
-- A first-cutoff price of two leaves half the attempts unfinished at one tick.
example : spent (fun _ ↦ 2) 1 = 3/2 := by norm_num [spent]
end CutoffRestartPriceInversionTest
