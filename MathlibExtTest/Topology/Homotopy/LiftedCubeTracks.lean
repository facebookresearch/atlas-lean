/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.Homotopy.LiftedCubeTracks
import Mathlib.Tactic

noncomputable section
open Topology HigherDeck
open scoped unitInterval
variable {E X N : Type*} [TopologicalSpace E] [TopologicalSpace X] [Nonempty N]

-- If the prescribed moving boundary projects to a constant track, the entire lifted
-- boundary is constant, even if the starting and finishing cubes themselves differ.
example (p : C(E, X)) (hp : IsCoveringMap p) (a : E) (u v : GenLoop N E a)
    (H : (p.comp u.val).Homotopy (p.comp v.val))
    (h : ∀ t z, z ∈ Cube.boundary N → H (t, z) = p a) : GenLoop.Homotopic u v := by
  obtain ⟨K, ⟨_, sides⟩, _⟩ := lift_cube_track p hp (Path.refl a) u v H h
  exact ⟨⟨K, fun t z hz ↦ (sides t z hz).trans (u.2 z hz).symm⟩⟩

end
