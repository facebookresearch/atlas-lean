/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.IntervalBurstConfusion
import Mathlib.Tactic

/-! # Ambiguity from interval bursts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1.1, Definitions 5.2–5.4 and Proposition 5.5, pp. 133–134. Vadhan compares ordinary Hamming balls to minimum distance. Here errors are charged by interval length rather than the number of substitutions. -/

open MathlibExt.InformationTheory.IntervalBurstConfusion Finset
namespace IntervalBurstConfusionTest
-- Placing the longer window first at zero wastes it. The opposite greedy order covers
-- all five sites: a singleton burst at zero, then a four-site burst starting at seven.
private def D : Finset ℕ := {0,7,8,9,10}
example : rest (rest D 4) 1 ≠ ∅ ∧ rest (rest D 1) 4 = ∅ := by decide +kernel
example : ∃ a b, ∀ i ∈ D, Window a 4 i ∨ Window b 1 i :=
  (greedy D 4 1).mpr (Or.inr (by decide +kernel))
-- Same Hamming weight, radically different burst ambiguity.
example : rest (rest ({0,3,6,9,12} : Finset ℕ) 1) 4 ≠ ∅ := by decide +kernel
end IntervalBurstConfusionTest
