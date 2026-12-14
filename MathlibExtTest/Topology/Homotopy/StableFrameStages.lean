/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.Homotopy.StableFrameStages
import Mathlib.Tactic

noncomputable section
open StableStiefel ContinuousMap

open Set Topology
-- The actual Euclidean Stiefel stage embeds with its ordinary subspace topology.
example (k q : ℕ) : IsClosedEmbedding (fun v ↦ stage k q (finite_stage k q v)) :=
  (stage_closedEmbedding k q).comp (finite_stage k q).isClosedEmbedding

end
