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

-- The right action is continuous for simultaneous changes of the frame and matrix.
example {A : Type*} [TopologicalSpace A] (v : C(A, Frames k n))
    (U : C(A, Matrix.orthogonalGroup (Fin k) ℝ)) : Continuous (fun a ↦ rotate (v a) (U a)) :=
  continuous_rotate.comp (v.continuous.prodMk U.continuous)

example (v : Frames k n) : rotate v 1 = v := rotate_one v

end
