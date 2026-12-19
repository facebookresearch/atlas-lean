/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ComplementBurstCoprimeBankTrades
import Mathlib.Tactic

/-! # Integer polarity trades for burst masks

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1.1, Definition 5.2, p. 133. Vadhan measures coordinate disagreements between words. The masks here are named intervals and their complements with a supplied template census. -/

namespace ComplementBurstCoprimeBankTradesTest
open MathlibExt.InformationTheory.ComplementBurstCoprimeBankTrades

example : delta 3 (-2) (fun _ : Fin 3 ↦ -3) (fun _ : Fin 4 ↦ 2)
    {0,1,2} ∅ false = -3 := by norm_num [delta, Fin.sum_univ_succ]

end ComplementBurstCoprimeBankTradesTest
