/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.SelfReplicatorSteadyStates
import Mathlib.Tactic.NormNum

/-!
# Tests for the steady states of the self-replicator model

With `E_M = K = 1` and `α = 1/2` the explicit steady state is `p* = 1`: the discriminant is
`0 ^ 2 + 4 * (1/2) * (1/2) = 1`, and at `(1, 1/2)` the precursor balance is
`(1/2) - 2 * (1/2) * (1/2) = 0` while the growth rate is `1/4`.
-/

namespace DomainsTest.Biology.Dynamics.SelfReplicatorSteadyStates

open MathlibExt.Biology.Dynamics.SelfReplicator

example :
    ((1 - 1 / 2) * 1 - 1 / 2 +
      Real.sqrt (((1 - 1 / 2) * 1 - 1 / 2) ^ 2 + 4 * (1 / 2) * (1 - 1 / 2) * 1 * 1)) /
        (2 * (1 / 2)) = (1 : ℝ) := by
  norm_num

example : (1 - 1 / 2 : ℝ) * 1 - (1 + 1) * (1 / (1 + 1)) * (1 / 2) = 0 := by
  have h := (selfReplicator_steadyStates 1 1 (1 / 2) one_pos one_pos
    ⟨by norm_num, by norm_num⟩).2.2.1
  norm_num at h ⊢

example : 0 < (1 / (1 + 1) : ℝ) * (1 / 2) :=
  by norm_num

example (E_M K : ℝ) (hE_M : 0 < E_M) (hK : 0 < K) :
    (1 - 1) * E_M - (1 + 0) * (0 / (K + 0)) * 1 = (0 : ℝ) :=
  (selfReplicator_steadyStates E_M K (1 / 2) hE_M hK ⟨by norm_num, by norm_num⟩).1.1

end DomainsTest.Biology.Dynamics.SelfReplicatorSteadyStates
