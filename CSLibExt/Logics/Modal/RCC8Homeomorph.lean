/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Modal.RCC8

/-!
# RCC8 regions under homeomorphisms

A homeomorphism sends a nonempty regular closed region to another such region, and its inverse
undoes this operation. All eight relation labels are preserved and reflected because the map
preserves interiors, disjointness, inclusion, and equality of the underlying sets.
-/

@[expose] public section

namespace Cslib.Modal.RCC8

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Map a region along a homeomorphism by taking the inverse image under its inverse. -/
def Region.mapHomeomorph (e : X ≃ₜ Y) (s : Region X) : Region Y where
  carrier := e.symm ⁻¹' s.carrier
  nonempty := by
    obtain ⟨x, hx⟩ := s.nonempty
    exact ⟨e x, by simpa only [Set.mem_preimage, Homeomorph.symm_apply_apply] using hx⟩
  closure_interior := by
    rw [← e.symm.preimage_interior, ← e.symm.preimage_closure, s.closure_interior]

/-- A point in the source region maps to a point in the image region, and conversely. -/
theorem Region.mem_mapHomeomorph_iff (e : X ≃ₜ Y) (s : Region X) (x : X) :
    e x ∈ (s.mapHomeomorph e).carrier ↔ x ∈ s.carrier := by
  simp only [Region.mapHomeomorph, Set.mem_preimage, Homeomorph.symm_apply_apply]

/-- The homeomorphism gives a bijection between the two full families of regions. -/
def Region.homeomorphEquiv (e : X ≃ₜ Y) : Region X ≃ Region Y where
  toFun := Region.mapHomeomorph e
  invFun := Region.mapHomeomorph e.symm
  left_inv s := by
    apply (holds_eq_iff _ _).mp
    change e.symm.symm ⁻¹' (e.symm ⁻¹' s.carrier) = s.carrier
    ext x
    simp
  right_inv t := by
    apply (holds_eq_iff _ _).mp
    change e.symm ⁻¹' (e.symm.symm ⁻¹' t.carrier) = t.carrier
    ext y
    simp

private theorem preimage_eq_iff {A B : Type*} {f : B → A}
    (hf : Function.Surjective f) (s t : Set A) : f ⁻¹' s = f ⁻¹' t ↔ s = t :=
  ⟨fun h => Set.preimage_injective.mpr hf h, congrArg (Set.preimage f)⟩

private theorem preimage_subset_iff {A B : Type*} {f : B → A}
    (hf : Function.Surjective f) (s t : Set A) : f ⁻¹' s ⊆ f ⁻¹' t ↔ s ⊆ t :=
  Set.preimage_subset_preimage_iff (fun x _ => hf x)

private theorem preimage_disjoint_iff {A B : Type*} {f : B → A}
    (hf : Function.Surjective f) (s t : Set A) :
    Disjoint (f ⁻¹' s) (f ⁻¹' t) ↔ Disjoint s t := by
  rw [Set.disjoint_left, Set.disjoint_left]
  constructor
  · intro h x hx hy
    obtain ⟨y, rfl⟩ := hf x
    exact h (a := y) hx hy
  · intro h y hy hz
    exact h (a := f y) hy hz

/-- Mapping both regions along a homeomorphism preserves and reflects every RCC8 label. -/
theorem Rel.holds_mapHomeomorph_iff (r : Rel) (e : X ≃ₜ Y) (s t : Region X) :
    r.Holds (s.mapHomeomorph e) (t.mapHomeomorph e) ↔ r.Holds s t := by
  cases r <;> simp only [Rel.Holds, Region.mapHomeomorph, ← e.symm.preimage_interior,
    preimage_disjoint_iff e.symm.surjective, preimage_subset_iff e.symm.surjective,
    ne_eq, preimage_eq_iff e.symm.surjective]

end Cslib.Modal.RCC8
