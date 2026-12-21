/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.FinitePanelUnseenTailRanks
import Mathlib.Tactic

/-! # Unseen rank tails under sampling without replacement

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24. Vadhan samples oracle values for an average. This exact finite tolerance calculation concerns extreme sampled ranks on a population with a strict order. -/

open MathlibExt.Probability.FinitePanelUnseenTailRanks Finset
namespace FinitePanelUnseenTailRanksTest
-- In ranks 0 through 5, one missing rank on either side forces extrema 1 and 4.
-- A three-position sample chooses one of the internal positions 2 and 3.
example : (panels 6 1 1 1).card=2 := by decide +kernel
end FinitePanelUnseenTailRanksTest
