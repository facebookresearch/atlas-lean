/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.Homotopy.MappingTorusSeam
import Mathlib.Tactic

noncomputable section
open MappingTorusPresentation FundamentalGroup Set Function
open scoped unitInterval
variable {X : Type*} [TopologicalSpace X] (f : C(X, X))

example : Injective (fiber f) := by
  intro x y h; rw [fiber_apply, fiber_apply, cylinder_eq] at h
  simpa using congrArg Prod.snd h

example (x y : X) : cylinder f (0, x) = cylinder f (0, y) ↔ f x = f y := by
  rw [cylinder_eq]; simp

end
