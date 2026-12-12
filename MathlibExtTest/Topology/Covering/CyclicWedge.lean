/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Covering.CyclicWedge

open CyclicWedgeCover

noncomputable section

-- A rotation carries the closing edge of the four-sheet polygon to its first edge,
-- with the same parameter, not a reversed path.
example {Y : Type*} [TopologicalSpace Y] (y₀ : Y) (t : unitInterval) :
    rotate y₀ 4 1 • edge y₀ 4 3 t = edge y₀ 4 0 t := by
  exact (rotate_edge y₀ 4 1 3 t).trans (congrArg (fun i : ZMod 4 => edge y₀ 4 i t) (by decide))

-- Distinct attachments project to the same point but are not identified in the total space.
example {Y : Type*} [TopologicalSpace Y] (y₀ y : Y) :
    projection y₀ 3 (attached y₀ 3 0 y) = projection y₀ 3 (attached y₀ 3 2 y) ∧
      attached y₀ 3 0 y ≠ attached y₀ 3 2 y := by
  refine ⟨(projection_attached y₀ 3 0 y).trans (projection_attached y₀ 3 2 y).symm, ?_⟩
  intro he
  exact (by decide : (0 : ZMod 3) ≠ 2) (attached_injective y₀ 3 y he)

-- Even over the intersection of the two axes, the fiber has the prescribed size.
example {Y : Type*} [TopologicalSpace Y] (y₀ : Y) :
    Nat.card ((projection y₀ 5) ⁻¹' {baseAttachment y₀ y₀}) = 5 := sheets y₀ 5 _
