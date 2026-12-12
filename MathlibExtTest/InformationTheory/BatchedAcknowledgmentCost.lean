/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.BatchedAcknowledgmentCost
import Mathlib.Tactic

open InformationTheory

-- At failure probability one half and unit costs, batches of one and two tie,
-- while a batch of three cannot minimize expected cost.
example : let F := fun k : ℕ => ((k+1:ℝ)+1)/(1-(1/2:ℝ)^(k+1))
    (∀ j,F 0≤F j) ∧ (∀ j,F 1≤F j) ∧ ¬(∀ j,F 2≤F j) := by
  intro F
  have h := (batched_acknowledgment_cost (1/2) 1 1 (by constructor <;> norm_num)
    (by norm_num) (by norm_num)).2.1
  refine ⟨by simpa [F] using (h 0).mpr (by norm_num),
    by simpa [F] using (h 1).mpr (by norm_num),?_⟩
  intro opt; have impossible := opt 0; norm_num [F] at impossible
