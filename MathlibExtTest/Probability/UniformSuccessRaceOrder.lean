/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.UniformSuccessRaceOrder
import Mathlib.Tactic

/-! # Winner probabilities with uniform tie breaking

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §2.2.3, independent repetitions, pp. 22–23. Vadhan samples and repeats random trials. The winner comparison here is for independent success marks with uniform tie breaking; it is not a race with replacement or a fixed priority rule. -/

open MathlibExt.Probability.UniformSuccessRaceOrder
namespace UniformSuccessRaceOrderTest
-- A third arm that always succeeds halves the winning-probability difference
-- between a sure-success arm and an always-failing arm.
example : win 1 0 [1]=1/2 ∧ win 0 1 [1]=0 := by norm_num [win,reward]
end UniformSuccessRaceOrderTest
