/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.Covering.MappingLogSheets
import Mathlib.Tactic

noncomputable section
open Set Function Topology MappingLog

-- A marked lift is unique on a connected source, not necessarily on a disconnected one.
example {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] (u v : C(X, ℝ)) (x₀ : X)
    (h : period X u = period X v) (e : u x₀ = v x₀) : u = v := by
  obtain ⟨k, hk, _⟩ := (same_projection X u v).mp h
  have zero : (k x₀ : ℝ) = 0 := by linarith [hk x₀]
  ext x; rw [hk x, k.continuous.isConst_of_preconnectedSpace x x₀, zero, add_zero]

end
