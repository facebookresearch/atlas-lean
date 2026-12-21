/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BinomialTestSilentReplication
import Mathlib.Tactic

/-! # When another independent trial cannot improve a binary decision

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, *Foundations and Trends in Theoretical Computer Science*, Vol. 7, Nos. 1–3 (2011), 1–336, §2.2.3, pp. 22–23. Vadhan describes using repeated trials for error reduction. The exact absence of gain at certain horizons for unequal bit laws is established here. -/

namespace BinomialTestSilentReplicationTest
open MathlibExt.Probability.BinomialTestSilentReplication

example : error 1 2 (1/3) 0 0 = 1 := by simp [error]

end BinomialTestSilentReplicationTest
