/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.MetricSpace.CollapseCompletion
import Mathlib.Tactic

noncomputable section
open MetricCollapse Metric TopologicalSpace Set Function Topology

-- Both collapse vertices correspond, including when the closed set is unbounded.
example {X : Type*} [MetricSpace X] (A : Closeds X) [Nonempty A] :
    completionEquiv A ((Space.vertex : Space A) : UniformSpace.Completion (Space A)) = .vertex :=
  (completionEquiv_coe A .vertex).trans (intoCompletion_vertex A)

end
