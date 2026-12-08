/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-!
# Minimum distance over an isometric group action

A finite range of distances suffices for attainment; the group and its orbits need not be finite.
-/

@[expose] public section

open Set

namespace IsometryEquiv

variable {G X : Type*} [Group G] [MetricSpace X] (A : G →* (X ≃ᵢ X))

/-- Infimum over all group elements, moving the second argument. -/
noncomputable def orbitDist (x y : X) : ℝ := ⨅ g : G, dist x (A g y)

theorem orbitDist_le (x y : X) (g : G) : orbitDist A x y ≤ dist x (A g y) :=
  ciInf_le ⟨0, by rintro _ ⟨_, rfl⟩; exact dist_nonneg⟩ g

/-- Finite distance range makes the infimum a minimum. -/
theorem orbitDist_attained {x y : X} (h : (range fun g => dist x (A g y)).Finite) :
    ∃ g, dist x (A g y) = orbitDist A x y :=
  (range_nonempty _).csInf_mem h

theorem orbitDist_self (x : X) : orbitDist A x x = 0 := by
  apply le_antisymm
  · simpa using orbitDist_le A x x 1
  · exact le_ciInf fun _ => dist_nonneg

theorem orbitDist_comm (x y : X) : orbitDist A x y = orbitDist A y x := by
  suffices h : ∀ a b, orbitDist A a b ≤ orbitDist A b a from (h x y).antisymm (h y x)
  intro a b
  apply le_ciInf
  intro g
  calc orbitDist A a b ≤ dist a (A g⁻¹ b) := orbitDist_le _ _ _ _
    _ = dist (A g a) b := by rw [← (A g).dist_eq a (A g⁻¹ b), map_inv, apply_inv_self]
    _ = _ := dist_comm _ _

/-- For a group acting by isometries on a metric space, the orbit distances satisfy
`orbitDist A x z ≤ orbitDist A x y + orbitDist A y z`. The infima need not be attained. -/
theorem orbitDist_triangle (x y z : X) : orbitDist A x z ≤ orbitDist A x y + orbitDist A y z := by
  apply sub_le_iff_le_add.mp
  apply le_ciInf
  intro g
  apply sub_le_iff_le_add.mpr
  apply sub_le_iff_le_add'.mp
  apply le_ciInf
  intro h
  apply sub_le_iff_le_add'.mpr
  calc orbitDist A x z ≤ dist x (A (g * h) z) := orbitDist_le _ _ _ _
    _ ≤ dist x (A g y) + dist y (A h z) := by
      simpa only [map_mul, mul_apply, (A g).dist_eq] using dist_triangle x (A g y) (A g (A h z))

/-- For finite distance range the zero classes are actual orbits, not just orbit closures. -/
theorem orbitDist_eq_zero_iff {x y : X} (h : (range fun g => dist x (A g y)).Finite) :
    orbitDist A x y = 0 ↔ ∃ g, x = A g y := by
  constructor
  · intro hz
    obtain ⟨g, hg⟩ := orbitDist_attained A h
    exact ⟨g, dist_eq_zero.mp (hg.trans hz)⟩
  · rintro ⟨g, rfl⟩
    exact le_antisymm (by simpa using orbitDist_le A (A g y) y g) (le_ciInf fun _ => dist_nonneg)

end IsometryEquiv
