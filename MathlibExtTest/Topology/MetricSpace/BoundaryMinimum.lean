/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.MetricSpace.BoundaryMinimum
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.NormNum

open Set Filter
open scoped Topology

-- On a closed interval there are no missing boundary points, even if a minimum is an endpoint.
example : ∃ x ∈ Icc (0 : ℝ) 1, IsMinOn id (Icc (0 : ℝ) 1) x := by
  apply isCompact_Icc.isBounded.exists_isMinOn_of_boundary_blowup
  · exact ⟨0, by norm_num⟩
  · exact continuous_id.continuousOn
  · rw [isClosed_Icc.closure_eq, sdiff_self]
    simp

-- The open endpoint is a genuine boundary barrier; the domain itself is not compact.
example : ∃ x ∈ Ioc (0 : ℝ) 1, IsMinOn (fun z : ℝ => z⁻¹) (Ioc 0 1) x := by
  apply (Metric.isBounded_Ioc 0 1).exists_isMinOn_of_boundary_blowup
  · exact ⟨1, by norm_num⟩
  · exact continuousOn_id.inv₀ fun z hz => hz.1.ne'
  · intro z hz u hu hlim
    rw [closure_Ioc zero_ne_one] at hz
    have hzero : z = 0 := by
      by_contra h
      exact hz.2 ⟨lt_of_le_of_ne hz.1.1 (Ne.symm h), hz.1.2⟩
    subst z
    exact tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hlim, .of_forall fun n => (hu n).1⟩)
