/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.MetricSpace.BoundaryMinimum
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.NormNum

open Set Filter
open scoped Topology

-- On a closed interval there are no missing boundary points, even if a minimum is an endpoint.
example : ∃ x ∈ Icc (0 : ℝ) 1, IsMinOn id (Icc (0 : ℝ) 1) x := by
  apply isCompact_Icc.isBounded.exists_isMinOn_of_boundary_blowup
  · exact ⟨0, by norm_num⟩
  · exact continuous_id.continuousOn
  · rw [isClosed_Icc.closure_eq, diff_self]
    simp
