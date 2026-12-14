/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.FiberBundle.GrassmannOrthogonalChart
import Mathlib.Tactic

noncomputable section
open Topology GrassmannFrame ContinuousMap
variable {k n : ℕ}
local notation "Frames " a:arg b:arg =>
  {v : Fin a → EuclideanSpace ℝ (Fin b) // Orthonormal ℝ v}

-- The order is right multiplication; no commutativity of the orthogonal group is imposed.
example (v : Frames k n) (U W : Matrix.orthogonalGroup (Fin k) ℝ) :
    plane (rotate (rotate v U) W) = plane v ∧
      columns (rotate (rotate v U) W) = columns v * (U.val * W.val) := by
  rw [rotate_mul, rotate_plane, rotate_columns]; exact ⟨rfl, rfl⟩

end
