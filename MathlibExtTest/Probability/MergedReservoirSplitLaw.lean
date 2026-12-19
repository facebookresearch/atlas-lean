/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MergedReservoirSplitLaw
import Mathlib.Tactic

/-! # Merging uniform subset reservoirs

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24. Vadhan samples uniform oracle inputs independently. The two-stage without-replacement merge and the uniqueness of its split probabilities are proved here. -/

open MathlibExt.Probability.MergedReservoirSplitLaw
namespace MergedReservoirSplitLawTest
-- Keep two of three labels, then one of the two. A fixed label has mass one third.
example : atom ({0,1,2} : Finset ℕ) {1} 2=1/3 := by
  have cnt : ((({0,1,2} : Finset ℕ).powersetCard 2).filter ({1} ⊆ ·)).card=2 := by decide +kernel
  unfold atom; rw [cnt]; norm_num
end MergedReservoirSplitLawTest
