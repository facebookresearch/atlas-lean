/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.SerialTransferSelection

/-!
# Tests for the serial-transfer model with selection

* the expected size at time `0` is the number `N` of founders;
* without selection the stopping time is `log γ / r`, whatever the number of mutants;
* the transition probabilities of the numbers of mutants sum to `1` for concrete parameters
  (`N = 5` founders, `k = 2` mutants, `r = 1`, `ϱ = 1/10`, `γ = 2`), in particular from the
  absorbing states `k = 0` and `k = N`.
-/

open Domains.Biology.PopulationGenetics.SerialTransferSelection

namespace DomainsTest.Biology.PopulationGenetics.SerialTransferSelection

example : meanSize 1 (1 / 10) 5 2 0 = 5 := meanSize_zero _ _ _ _

/-- With `γ = e`, `r = 1` and no selection, `σ_k = 1`. -/
example (k : ℕ) : stopTime 1 0 (Real.exp 1) 5 k = 1 := by
  have hγ : 1 < Real.exp 1 := by simp
  rw [stopTime_zero_selection one_pos hγ (by norm_num)]
  simp

example : HasSum (dayTransition 1 (1 / 10) 2 5 2) 1 :=
  hasSum_dayTransition (by norm_num) (by norm_num) (by norm_num)

/-- From the absorbing state `k = 0` (no mutant) and `k = N` (all mutants). -/
example : HasSum (dayTransition 1 (1 / 10) 2 5 0) 1 :=
  hasSum_dayTransition (by norm_num) (by norm_num) (by norm_num)

example : HasSum (dayTransition 1 (1 / 10) 2 5 5) 1 :=
  hasSum_dayTransition (by norm_num) (by norm_num) le_rfl

end DomainsTest.Biology.PopulationGenetics.SerialTransferSelection
