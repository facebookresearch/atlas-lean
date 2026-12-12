/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.SlidingSourceWindowBalance
import Mathlib.Tactic

/-! # Exact extraction on consecutive sources

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.1, Definitions 6.1–6.2, pp. 168–169; §6.1.2, Definition 6.9, p. 173. Vadhan defines deterministic extraction and min-entropy sources. This finite family restricts the source support to intervals, making the exact sliding-window classification possible. -/

open MathlibExt.Probability.SlidingSourceWindowBalance Finset
namespace SlidingSourceWindowBalanceTest
-- A block 1100 repeated has two ones in all length-four windows. Changing just bit
-- four breaks the second window, although the first window is unchanged.
private def f (i : ℕ) := decide (i%4<2)
example : ones f 4 0 = 2 ∧ ones f 4 1 = 2 ∧ ones (fun i ↦ if i=4 then false else f i) 4 1 = 1 := by
  decide +kernel
end SlidingSourceWindowBalanceTest
