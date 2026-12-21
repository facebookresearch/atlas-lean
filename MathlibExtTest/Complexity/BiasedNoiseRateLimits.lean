/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.BiasedNoiseRateLimits
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset Real Filter
open scoped BigOperators Topology

-- At `q = 4`: the right-hand fair limit is `1 / √3`.
example : Tendsto (fun u : ℝ => sqrt (sinh (u / 4) / sinh ((1 - 1 / 4) * u))) (𝓝[>] 0)
    (𝓝 (1 / sqrt 3)) := by
  have h := (biased_noise_rate_limits.1 4 (by norm_num)).1
  norm_num at h ⊢
  exact h

-- At `q = 4`: the rare-atom ratio has denominator `l(u)^(1/4)`.
example : Tendsto (fun u : ℝ => sqrt (sinh (u / 4) / sinh ((1 - 1 / 4) * u)) /
    (1 / (1 + exp u)) ^ (1 / 4 : ℝ)) atTop (𝓝 1) := by
  have h := (biased_noise_rate_limits.1 4 (by norm_num)).2
  norm_num at h ⊢
  exact h

-- At `u = 1`: the large-exponent prefactor is `√(1 / sinh 1)`.
example : Tendsto (fun q : ℝ => sqrt q * sqrt (sinh (1 / q) / sinh ((1 - 1 / q) * 1))) atTop
    (𝓝 (sqrt (1 / sinh 1))) :=
  biased_noise_rate_limits.2.1 1 one_pos

-- The fourth conclusion: `u / sinh u` is asymptotic to `2 l(u) u`.
example : Tendsto (fun u : ℝ => (u / sinh u) / (2 * (1 / (1 + exp u)) * u)) atTop (𝓝 1) :=
  biased_noise_rate_limits.2.2
