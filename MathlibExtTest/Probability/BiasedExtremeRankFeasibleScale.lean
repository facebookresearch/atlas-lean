/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BiasedExtremeRankFeasibleScale
import Mathlib.Tactic

/-! # Feasible bias in extremal rank records

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.4, Definition 3.29, p. 71. Vadhan samples and aggregates oracle values. This inverse compares two separately reported extrema of independent heterogeneous draws. -/

namespace BiasedExtremeRankFeasibleScaleTest
open MathlibExt.Probability.BiasedExtremeRankFeasibleScale

example : fits (fun _ : Unit ↦ 1/2) (fun _ ↦ 5/32) 2 (fun _ ↦ 1/4) (fun _ ↦ 3/4) := by
  refine ⟨by norm_num,monotone_const,monotone_const,?_⟩; intro i; norm_num

end BiasedExtremeRankFeasibleScaleTest
