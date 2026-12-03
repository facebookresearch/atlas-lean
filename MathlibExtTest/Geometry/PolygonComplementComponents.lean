/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import WantedExt.Geometry.PolygonComplementComponentsWanted
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Tactic.NormNum

/-! Regression tests for the two-cell bound and the actual polygonal boundary. -/

open EuclideanGeometry Set MathlibExt.Geometry.SegmentVisibilityShared

-- No outside point contributes a spurious empty component.
example : componentFamily (∅ : Set Bool) = ∅ := by simp [componentFamily]

-- A discrete pair attains two, not one (and not three with an empty component).
example : (componentFamily (univ : Set Bool)).encard = 2 := by
  have he : componentFamily (univ : Set Bool) = {{true}, {false}} := by
    ext U
    simp only [componentFamily, mem_image, mem_univ, true_and, connectedComponentIn_univ,
      connectedComponent_eq_singleton, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨b, rfl⟩
      cases b <;> simp
    · rintro (rfl | rfl)
      · exact ⟨true, rfl⟩
      · exact ⟨false, rfl⟩
  rw [he, encard_pair (by simp)]

-- The two covers need not be disjoint: both can consist of the same cell.
example (x : ℝ) :
    (componentFamily ((⋃ _ : Unit, ({x} : Set ℝ)) ∪ (⋃ _ : Unit, ({x} : Set ℝ)))).encard ≤ 2 :=
  componentFamily_cells_le_two _ _ (fun _ => isPreconnected_singleton)
    (fun _ => isPreconnected_singleton) (fun _ _ => .refl) (fun _ _ => .refl)

-- The actual quotient type of connected components has the same extended cardinality.
example (s : Set (ℝ × ℝ)) : ENat.card (ConnectedComponents s) = (componentFamily s).encard :=
  ENat.card_congr (componentFamilyEquiv s)

-- The closing edge is present even when its endpoints have the same x-coordinate.
private def triangle (i : Fin 3) : ℝ × ℝ := ![(0, 0), (1, 0), (0, 1)] i

example : ((0 : ℝ), 1) ∈ edge triangle 2 := left_mem_segment ℝ _ _
example : ((0 : ℝ), 0) ∈ edge triangle 2 := right_mem_segment ℝ _ _
