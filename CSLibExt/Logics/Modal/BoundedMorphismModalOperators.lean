/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Modal.Kripke
public import Mathlib.Data.Set.Basic

/-!
# Bounded morphisms from tests on singletons

On sets of worlds, diamond takes the existential inverse image of the
accessibility relation. The two inclusions comparing diamond with preimage
under a world map recover forth and back separately. It is enough to test
each inclusion on singleton sets. Atomic preservation is independent of
these edge conditions and is still needed to construct a bounded morphism.
-/

public section

namespace Cslib.Modal

universe u v a

variable {W : Type u} {V : Type v} {Atom : Type a}

/-- The worlds with an immediate successor in the given set. -/
@[expose] def KripkeModel.successorDiamond (M : KripkeModel W Atom) (s : Set W) : Set W :=
  {x | ∃ y, M.rel x y ∧ y ∈ s}

namespace BoundedMorphism

variable {M : KripkeModel W Atom} {N : KripkeModel V Atom} (f : W → V)

/-- Forth is exactly the inclusion from source diamond to target diamond under preimage. -/
theorem diamond_preimage_forth_iff :
    (∀ x y, M.rel x y → N.rel (f x) (f y)) ↔
      ∀ s : Set V, M.successorDiamond (f ⁻¹' s) ⊆ f ⁻¹' N.successorDiamond s := by
  constructor
  · rintro forth s x ⟨y, edge, hy⟩
    exact ⟨f y, forth x y edge, hy⟩
  · intro h x y edge
    obtain ⟨v, hv, eq⟩ := h {f y} (show x ∈ M.successorDiamond (f ⁻¹' {f y}) from
      ⟨y, edge, rfl⟩)
    change v = f y at eq
    rwa [eq] at hv

/-- Back is exactly the reverse inclusion, from target diamond to source diamond. -/
theorem diamond_preimage_back_iff :
    (∀ x v, N.rel (f x) v → ∃ y, M.rel x y ∧ f y = v) ↔
      ∀ s : Set V, f ⁻¹' N.successorDiamond s ⊆ M.successorDiamond (f ⁻¹' s) := by
  constructor
  · rintro back s x ⟨v, edge, hv⟩
    obtain ⟨y, hy, rfl⟩ := back x v edge
    exact ⟨y, hy, hv⟩
  · intro h x v edge
    obtain ⟨y, hy, eq⟩ := h {v} (show x ∈ f ⁻¹' N.successorDiamond {v} from ⟨v, edge, rfl⟩)
    exact ⟨y, hy, eq⟩

/-- If preimage commutes with diamond on singletons, it commutes on every set. -/
theorem diamond_preimage_iff_singletons :
    (∀ s : Set V, M.successorDiamond (f ⁻¹' s) = f ⁻¹' N.successorDiamond s) ↔
      ∀ v : V, M.successorDiamond (f ⁻¹' {v}) = f ⁻¹' N.successorDiamond {v} := by
  refine ⟨fun h v ↦ h {v}, fun h s ↦ Set.Subset.antisymm ?_ ?_⟩
  · rintro x ⟨y, edge, hy⟩
    have hx : x ∈ M.successorDiamond (f ⁻¹' {f y}) := ⟨y, edge, rfl⟩
    rw [h (f y)] at hx
    obtain ⟨v, hv, eq⟩ := hx
    change v = f y at eq
    subst v
    exact ⟨f y, hv, hy⟩
  · rintro x ⟨v, edge, hv⟩
    have hx : x ∈ f ⁻¹' N.successorDiamond {v} := ⟨v, edge, rfl⟩
    rw [← h v] at hx
    obtain ⟨y, hy, eq⟩ := hx
    change f y = v at eq
    exact ⟨y, hy, show f y ∈ s from eq.symm ▸ hv⟩

/-- The world map of a bounded morphism commutes with the existential modality. -/
theorem diamond_preimage (g : BoundedMorphism M N) (s : Set V) :
    M.successorDiamond (g ⁻¹' s) = g ⁻¹' N.successorDiamond s :=
  Set.Subset.antisymm
    ((diamond_preimage_forth_iff g).mp (fun _ _ ↦ g.forth) s)
    ((diamond_preimage_back_iff g).mp (fun _ _ ↦ g.back) s)

/-- An atom-preserving map that commutes with diamond on singleton sets is a bounded morphism. -/
@[expose] def ofDiamondSingletons (atom : ∀ w p, M.valuation w p ↔ N.valuation (f w) p)
    (single : ∀ v : V, M.successorDiamond (f ⁻¹' {v}) = f ⁻¹' N.successorDiamond {v}) :
    BoundedMorphism M N where
  toFun := f
  atom_iff := atom
  forth := fun {x y} ↦ (diamond_preimage_forth_iff f).mpr
    (fun s ↦ ((diamond_preimage_iff_singletons f).mpr single s).le) x y
  back := fun {x v} ↦ (diamond_preimage_back_iff f).mpr
    (fun s ↦ ((diamond_preimage_iff_singletons f).mpr single s).ge) x v

/-- For a map already known to preserve atoms, the singleton diamond tests are
necessary and sufficient to be the world map of a bounded morphism. -/
theorem exists_boundedMorphism_iff_diamond_singletons
    (atom : ∀ w p, M.valuation w p ↔ N.valuation (f w) p) :
    (∃ g : BoundedMorphism M N, g.toFun = f) ↔
      ∀ v : V, M.successorDiamond (f ⁻¹' {v}) = f ⁻¹' N.successorDiamond {v} := by
  constructor
  · rintro ⟨g, rfl⟩ v
    exact diamond_preimage g {v}
  · intro h
    exact ⟨ofDiamondSingletons f atom h, rfl⟩

end BoundedMorphism
end Cslib.Modal
