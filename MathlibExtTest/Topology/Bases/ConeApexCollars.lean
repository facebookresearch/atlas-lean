/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.Bases.ConeApexCollars
import Mathlib.Tactic

noncomputable section
open Set Filter Topology ConeApex

-- Uniform height control is about neighborhoods, not equality of every open set with a collar.
example {X : Type*} [TopologicalSpace X] [Nonempty X] [CompactSpace X]
    {U : Set (TopCat.cone (TopCat.of X))} (h : U ∈ 𝓝 (TopCat.conePoint (TopCat.of X) PUnit.unit)) :
    ∃ V ∈ 𝓝 (1 : unitInterval), height X ⁻¹' V ⊆ U := by
  rw [uniform_collars] at h; exact Filter.mem_comap.mp h

end
