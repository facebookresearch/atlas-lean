/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.FiberBundle.GrassmannFrameSpan
import Mathlib.Tactic

noncomputable section
open Topology GrassmannFrame ContinuousMap
variable {k n : ℕ}
local notation "Frames " a:arg b:arg =>
  {v : Fin a → EuclideanSpace ℝ (Fin b) // Orthonormal ℝ v}

-- A continuously varying ordered frame yields a continuous family in main's graph topology.
example {A : Type*} [TopologicalSpace A] (s : C(A, Frames k n)) :
    Continuous (fun x ↦ plane (s x)) := continuous_plane.comp s.continuous

end
