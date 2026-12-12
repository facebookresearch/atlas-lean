/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BipartiteResamplingEnergy
import Mathlib.Tactic

/-! # Energy of a bipartite resampling walk

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, finite transition rows, pp. 35–37; §4.1.2, spectral expansion, pp. 84–85. Vadhan describes the spectral action of walk matrices. Here a supplied finite joint law defines both conditional moves; their nonnegative quadratic form and the equality criteria are derived separately. -/

open MathlibExt.Probability.BipartiteResamplingEnergy Finset
namespace BipartiteResamplingEnergyTest
-- The column forgets a fair row completely. A score taking opposite unit values thus
-- has zero conditional mean and is annihilated by one sweep.
private def w (_ : Bool) (_ : Unit) : ℝ := 1
private def g (i : Bool) : ℝ := if i then 1 else -1
example : mean w g ()=0 ∧ sweep w g true=0 := by norm_num [mean,sweep,w,g,Fintype.sum_bool]
end BipartiteResamplingEnergyTest
