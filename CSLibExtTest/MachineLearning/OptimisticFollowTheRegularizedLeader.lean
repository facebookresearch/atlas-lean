/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.OptimisticFollowTheRegularizedLeader

/-!
# Tests for optimistic follow the regularized leader

* The first play of a run minimizes `η ℓ 0 + R`: the loss `ℓ 0` is the prediction for round `1`.
* On a one-point set, the constant sequence is a run for every regularizer, step size and losses.
-/

namespace CSLibExtTest.MachineLearning.OptimisticFollowTheRegularizedLeader

open Cslib.MachineLearning.OptimisticFollowTheRegularizedLeader

example {K : Set ℝ} {R : ℝ → ℝ} {η : ℝ} {ℓ : ℕ → ℝ →L[ℝ] ℝ} {x : ℕ → ℝ}
    (hx : IsOptimisticFTRLRun K R η ℓ x) :
    x 1 ∈ K ∧ IsMinOn (fun y => η * ℓ 0 y + R y) K (x 1) := by
  simpa using hx.2 0

example (R : ℝ → ℝ) (η : ℝ) (ℓ : ℕ → ℝ →L[ℝ] ℝ) :
    IsOptimisticFTRLRun ({0} : Set ℝ) R η ℓ fun _ => 0 :=
  ⟨⟨Set.mem_singleton 0, fun y hy => by simp_all⟩,
    fun _ => ⟨Set.mem_singleton 0, fun y hy => by simp_all⟩⟩

end CSLibExtTest.MachineLearning.OptimisticFollowTheRegularizedLeader
