/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.CommonOffsetIntervalRounding
import Mathlib.Tactic

/-! # Joint interval rounding by a uniform offset

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24. Vadhan estimates an oracle average from independent samples. Here one correlated offset yields simultaneous interval balance and unbiased counts. -/

open MathlibExt.Probability.CommonOffsetIntervalRounding Finset
namespace CommonOffsetIntervalRoundingTest
-- Starting at numerator three and advancing seven fifths, the count is two on two of
-- the five offsets. Adjacent pieces share their boundary and cannot disagree on its rounding.
example : #{t ∈ range 5 | blocks 5 3 7 t=2} = 2 ∧
    (∑ t ∈ range 5,blocks 5 3 7 t)=7 := by decide +kernel
end CommonOffsetIntervalRoundingTest
