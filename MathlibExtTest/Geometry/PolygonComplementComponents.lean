/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.Geometry.PolygonComplementComponents
import Mathlib.Topology.Connected.TotallyDisconnected

/-! Regression tests for the component family and its two-cover bound. -/

open EuclideanGeometry Set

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
example {X : Type*} [TopologicalSpace X] (x : X) :
    (componentFamily ((⋃ _ : Unit, ({x} : Set X)) ∪ (⋃ _ : Unit, ({x} : Set X)))).encard ≤ 2 :=
  componentFamily_cells_le_two _ _ (fun _ => isPreconnected_singleton)
    (fun _ => isPreconnected_singleton) (fun _ _ => .refl) (fun _ _ => .refl)

-- A consumer of the proved library obtains the usual cardinality of the subtype quotient.
example {X : Type*} [TopologicalSpace X] (s : Set X) :
    ENat.card (ConnectedComponents s) = (componentFamily s).encard :=
  ENat.card_congr (componentFamilyEquiv s)
