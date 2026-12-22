/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BernoulliSubsetPowerRisk
import Mathlib.Tactic

/-! # Risk of shared-sample Bernoulli power estimates

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, variance expansion, pp. 68–69. Vadhan estimates a mean and uses covariance expansions. Here the target is a nonlinear power and the overlapping product statistics are not independent. -/

open MathlibExt.Probability.BernoulliSubsetPowerRisk Finset
namespace BernoulliSubsetPowerRiskTest
-- The outcome (false,true) makes exactly one of the singleton tests succeed; the
-- test on both positions fails, although its probability mass under the fair coin is 1/4.
example : hit {true} id=1 ∧ hit (univ : Finset Bool) id=0 ∧
    StatMech.configWeight (1/2) (id : Bool → Bool)=1/4 := by
  norm_num [hit,StatMech.configWeight,StatMech.edgeWeight,Fintype.prod_bool]
end BernoulliSubsetPowerRiskTest
