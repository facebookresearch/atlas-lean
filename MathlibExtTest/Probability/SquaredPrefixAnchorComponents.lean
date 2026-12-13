/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.SquaredPrefixAnchorComponents
import Mathlib.Tactic

/-! # Signed checks for squared binary prefix means

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.4, conditional decisions along prefixes, pp. 59–60. Vadhan follows conditional success probabilities down a binary choice tree. Here signed centered means are read only through squares and selected sign anchors. -/

namespace SquaredPrefixAnchorComponentsTest
open MathlibExt.Probability.SquaredPrefixAnchorComponents

example : link (fun p l r : ℕ ↦ p=0 ∧ l=1 ∧ r=2)
    (fun i ↦ if i=1 then 1 else if i=2 then -1 else 0) 1 2 := by
  refine ⟨by norm_num,by norm_num,0,1,2,by simp,by simp,by simp⟩

end SquaredPrefixAnchorComponentsTest
