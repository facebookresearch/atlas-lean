/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.SelfReplicatorOptimalAllocation
import Mathlib.Tactic.NormNum

/-!
# Tests for the growth-optimal constant allocation of the self-replicator model

With `E_M = K = 1` we have `√(K E_M) = 1`, so `α*_opt = 2/4 = 1/2` and `μ*_opt = 1/4`. The
steady state at `α = 1/2` found for the steady-state page, `(p, r) = (1, 1/2)`, has growth rate
`1/4`, the maximal value.
-/

namespace DomainsTest.Biology.Dynamics.SelfReplicatorOptimalAllocation

open MathlibExt.Biology.Dynamics.SelfReplicator

example : (1 : ℝ) / (1 + 2 * Real.sqrt (1 * 1) + 1) = 1 / 4 := by
  norm_num

example : (1 / (1 + 1) : ℝ) * (1 / 2) ≤ 1 / (1 + 2 * Real.sqrt (1 * 1) + 1) :=
  (selfReplicator_growthOptimal 1 1 one_pos one_pos).1 (1 / 2) ⟨by norm_num, by norm_num⟩ 1
    (1 / 2) ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num)

example : ∃ p r : ℝ, 0 < p ∧ (p / (1 + p)) * r = 1 / 4 := by
  obtain ⟨p, r, ⟨hp, -⟩, -, -, hμ⟩ := (selfReplicator_growthOptimal 1 1 one_pos one_pos).2
  exact ⟨p, r, hp, by rw [hμ]; norm_num⟩

end DomainsTest.Biology.Dynamics.SelfReplicatorOptimalAllocation
