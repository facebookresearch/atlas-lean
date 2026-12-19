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

-- The two endpoint classes are already upstairs; no surjectivity on classes is needed.
example (p : C(E, X)) (hp : IsCoveringMap p) {a b : E} (η : Path a b)
    (u : HomotopyGroup (Fin 1) E a) (v : HomotopyGroup (Fin 1) E b)
    (h : Tracks (η.map p.continuous) (HomotopyGroup.mapOfEq p rfl u)
      (HomotopyGroup.mapOfEq p rfl v)) : Tracks η u v := (covering_tracks p hp η u v).mp h

example (p : C(E, X)) (hp : IsCoveringMap p) {a b : E} (η : Path a b)
    (u : HomotopyGroup ℕ E a) (v : HomotopyGroup ℕ E b) (h : ¬ Tracks η u v) :
    ¬ Tracks (η.map p.continuous) (HomotopyGroup.mapOfEq p rfl u) (HomotopyGroup.mapOfEq p rfl v) :=
  fun h' ↦ h ((covering_tracks p hp η u v).mp h')

end
