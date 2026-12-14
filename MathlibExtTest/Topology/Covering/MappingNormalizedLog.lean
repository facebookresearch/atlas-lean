/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.Covering.MappingNormalizedLog
import Mathlib.Tactic

noncomputable section
open Set Function Topology MappingLog

-- Constant shifts change the chosen real lift, but leave the normalized coordinate unchanged.
example {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [PreconnectedSpace X]
    (f : C(X, UnitAddCircle)) (x₀ : X) (u : C(X, ℝ)) (r : ℝ) :
    (coordinates f x₀ (project X f (u + ContinuousMap.const X r))).2 =
      (coordinates f x₀ (project X f u)).2 := by
  apply Subtype.ext; ext x; rw [coordinates_log, coordinates_log]
  change u x + r - (u x₀ + r) = u x - u x₀; abel

end
