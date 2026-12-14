/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.MetricSpace.CollapseCauchy
import Mathlib.Tactic

noncomputable section
open MetricCollapse Metric TopologicalSpace Set Function Topology

-- A sequence can fail the ambient Cauchy test but still converge to the collapse point.
example {X : Type*} [MetricSpace X] (A : Closeds X) [Nonempty A] (x : ℕ → X)
    (h : CauchySeq (project A ∘ x)) (hx : ¬ CauchySeq x) :
    Filter.Tendsto (project A ∘ x) Filter.atTop (𝓝 .vertex) :=
  (tendsto_vertex_iff A x).mpr (((cauchy_project_iff A x).mp h).resolve_left hx)

end
