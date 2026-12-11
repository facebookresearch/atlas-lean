/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.LastRankPopulationEstimate
import Mathlib.Tactic

/-! # Population size from a uniform subset maximum

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24. Vadhan estimates an oracle average from independent points on a known population. The maximum-based inference for unknown size without replacement is derived here. -/

open MathlibExt.Probability.LastRankPopulationEstimate Finset
namespace LastRankPopulationEstimateTest
-- The six pairs drawn from labels 1,...,4 have maxima 2,3,4 with multiplicities 1,2,3.
-- The raw maximum averages 10/3; its corrected estimate has expectation four.
example : #(((range 4).powersetCard 2).filter (fun S ↦ lastLabel S=4)) = 3 := by decide +kernel
example : (estimate 1 2 + 2*estimate 1 3 + 3*estimate 1 4)/6 = 4 := by norm_num [estimate]
end LastRankPopulationEstimateTest
