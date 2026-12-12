/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.UnequalTwoCutMixtureFibers
import Mathlib.Tactic

/-! # Identifying an unequal mixture of two cuts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.4, random cuts and crossing probabilities, pp. 31–32. Vadhan uses random colorings to score cut edges. Identification of two latent cuts from pairwise crossing rates is proved here. -/

namespace UnequalTwoCutMixtureFibersTest
open MathlibExt.Combinatorics.UnequalTwoCutMixtureFibers
example : crossing (1/4) (fun p : Bool × Bool ↦ p.1) (fun p ↦ p.2)
    (true,false) (true,true)=3/4 := by
  norm_num [crossing]
end UnequalTwoCutMixtureFibersTest
