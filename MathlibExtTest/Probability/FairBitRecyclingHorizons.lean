/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.FairBitRecyclingHorizons
import Mathlib.Tactic

/-! # Horizon-optimal uniform sampling from fair bits

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.2.1, uniform random coins, pp. 17–18; §2.3.1, Computational Problem 2.23, p. 24. Vadhan uses unbiased independent bits as an algorithmic resource. The variable-length reservoir for a non-dyadic uniform law and its exact prefix bound are derived here. -/

open MathlibExt.Probability.FairBitRecyclingHorizons Finset
namespace FairBitRecyclingHorizonsTest
-- For six outputs, eight three-bit prefixes suffice to commit one to each label; retain
-- the other two. By depth five, five prefixes per output have stopped and two are live.
example : ledger 6 3 = (1,2) ∧ ledger 6 5 = (5,2) := by decide +kernel
example : ledger 1 0 = (1,0) := by decide +kernel
end FairBitRecyclingHorizonsTest
