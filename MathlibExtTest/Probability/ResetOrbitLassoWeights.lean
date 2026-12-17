/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ResetOrbitLassoWeights
import Mathlib.Tactic

/-! # Stationary weights of a restarted eventual cycle

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, finite walk transition matrices, pp. 35–36. Vadhan evolves finite graph walks. Here a deterministic successor orbit and a positive restart probability give a finite lasso formula; a general spectral PageRank law is not assumed. -/

open MathlibExt.Probability.ResetOrbitLassoWeights
namespace ResetOrbitLassoWeightsTest
-- For a two-cycle with continuation one half, the discounted mass at the starting
-- state is two thirds after summing all revisits. Counting only one lap loses mass.
example : (1-(1/2:ℝ))*block (1/2) (fun i ↦ if i=0 then 1 else 0) 0 2/(1-(1/2)^2)=2/3 := by
  norm_num [block]
end ResetOrbitLassoWeightsTest
