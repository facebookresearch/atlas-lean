/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.FiberBundle.GrassmannLocalFrame
import Mathlib.Tactic

noncomputable section
open Topology GrassmannFrame ContinuousMap
variable {k n : ℕ}
local notation "Frames " a:arg b:arg =>
  {v : Fin a → EuclideanSpace ℝ (Fin b) // Orthonormal ℝ v}

-- The section exists on the whole stated norm neighborhood, including the reference plane.
example (u : Frames k n) (P : RealGrassmannian k n)
    (h : ‖projector (plane u) - projector P‖ < 1) :
    plane (localFrame u ⟨P, near_mem_patch u P h⟩) = P := localFrame_plane ..

example (u : Frames k n) (P : RealGrassmannian k n) (h : ‖projector (plane u) - projector P‖ < 1) :
    LinearIndependent ℝ (fun i ↦ projector P (u.val i)) :=
  (mem_patch_iff u P).mp (near_mem_patch u P h)

end
