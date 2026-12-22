/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Transcriptomics.ConsistentGroupIsoformGibbs

/-! # Tests for the ergodic averages of the MSIQ estimate -/

open WantedExt.Biology.ConsistentGroupIsoformWanted Cslib.MachineLearning.Bayesian

-- With two isoforms, unit Dirichlet parameters and no reads, the pooled estimate is `1 / 2`.
example (s : State 1 1 (fun _ ↦ 0)) :
    pooledEstimate (fun _ ↦ (1 : ℝ)) s 0 = 1 / 2 := by
  simp [pooledEstimate, pooledCount, pooledSize, counts]

-- The pooled estimate always lies in `[0, 1]` for positive Dirichlet parameters.
example {n D : ℕ} {N : Fin D → ℕ} (s : State n D N) (j : Fin (n + 1)) :
    0 ≤ pooledEstimate (fun _ ↦ (1 : ℝ)) s j ∧ pooledEstimate (fun _ ↦ (1 : ℝ)) s j ≤ 1 :=
  ⟨pooledEstimate_nonneg (fun _ ↦ one_pos) s j, pooledEstimate_le_one (fun _ ↦ one_pos) s j⟩
