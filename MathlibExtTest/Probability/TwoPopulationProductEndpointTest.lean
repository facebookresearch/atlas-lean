/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.TwoPopulationProductEndpointTest
import Mathlib.Tactic

/-! # Product endpoints on a line through two observed populations

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.1–3.5.2, pairwise independence, pp. 62–64; §6.1.2, mixtures of sources, pp. 173–174. Vadhan discusses independence and finite mixtures. This two-population observation, quadratic test and component identification are proved here. -/

open MathlibExt.Probability.TwoPopulationProductEndpointTest
namespace TwoPopulationProductEndpointTestTest
-- A balanced mixture of opposite deterministic populations has positive dependence.
example : mix 0 0 1 1 (1/2)=(1/2,1/2,1/2) := by norm_num [mix]
end TwoPopulationProductEndpointTestTest
