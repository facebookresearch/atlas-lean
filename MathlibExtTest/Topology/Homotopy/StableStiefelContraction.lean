/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.Homotopy.StableStiefelContraction
import Mathlib.Tactic

noncomputable section
open StableStiefel ContinuousMap

open Set
open scoped unitInterval
-- A homotopy with the whole track in one larger finite stage, not just nullity in the union.
example (k q : ℕ) : ∃ H : (stage k q).Homotopy (.const _ (center k)),
    ∀ v t, H (t, v) ∈ range (stage k (q + k)) := by
  let H := (contraction k).compContinuousMap (stage k q)
  exact ⟨H, fun v t ↦ track_bound k q v t⟩

end
