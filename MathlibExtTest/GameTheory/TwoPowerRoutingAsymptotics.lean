/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.TwoPowerRoutingAsymptotics
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MathlibExtTest.GameTheory.TwoPowerRoutingAsymptotics

open MathlibExt.GameTheory.TwoPowerRouting Filter Set
open scoped Topology

-- Equal latencies at demand two, versus an explicit cheaper feasible split.
example : Wardrop 1 2 2 1 ∧ cost 1 2 2 (9 / 10) < cost 1 2 2 1 := by
  norm_num [Wardrop, cost]

-- At demand 5/2 the global minimum cost is 13/4. The gap factors on the entire feasible set,
-- so this test does not treat a root of the marginal-cost equation as a minimizer by fiat.
example : cost 1 2 (5 / 2) (load 1 2 (3 / 2) (5 / 2)) = 13 / 4 := by
  obtain ⟨hf, ho⟩ := optimal_split (by norm_num : (0:ℝ) < 1) (by norm_num : (1:ℝ) < 2)
    (by norm_num : (0:ℝ) < 5 / 2)
  norm_num at hf ho
  apply le_antisymm
  · have h := ho 1 (by norm_num) (by norm_num)
    norm_num [cost] at h ⊢
    exact h
  · let z := load 1 2 (3 / 2) (5 / 2)
    have hz : 0 ≤ z := hf.1
    change 13 / 4 ≤ cost 1 2 (5 / 2) z
    norm_num [cost, Real.rpow_two]
    nlinarith [mul_nonneg (sq_nonneg (z - 1)) (show 0 ≤ z + 3 by linarith)]

-- The quadratic example and a genuinely nonintegral pair of exponents.
example : Tendsto (fun M : ℝ => (poa 1 2 M - 1) / M) (𝓝[>] 0) (𝓝 (1 / 4)) := by
  convert tendsto_normalized_poa (by norm_num : (0:ℝ) < 1) (by norm_num : (1:ℝ) < 2) using 1 <;>
    norm_num

example : Tendsto (fun M : ℝ => (poa (1 / 2) 1 M - 1) / M) (𝓝[>] 0) (𝓝 (5 / 27)) := by
  convert tendsto_normalized_poa (by norm_num : (0:ℝ) < 1 / 2) (by norm_num : (1:ℝ) / 2 < 1)
    using 1 <;> norm_num

end MathlibExtTest.GameTheory.TwoPowerRoutingAsymptotics
