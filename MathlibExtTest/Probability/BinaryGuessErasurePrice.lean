/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BinaryGuessErasurePrice
import Mathlib.Tactic

/-! # The cost of hiding binary side information

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.4, Problem 6.7(1), average min-entropy and guessing, p. 206. Vadhan asks about the greatest guessing probability with side information. Selective erasure costs and the two signed price certificates are proved here. -/

namespace BinaryGuessErasurePriceTest
open MathlibExt.Probability.BinaryGuessErasurePrice
example : best (fun b : Bool ↦ if b then 3 else 1) (fun b ↦ if b then 1 else 3)
    (fun _ ↦ 1/2)=5 := by norm_num [best,Fintype.sum_bool]
end BinaryGuessErasurePriceTest
