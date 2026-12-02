/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Euclidean.Crystallographic.Finiteness

/-!
# Tests for the finiteness of crystallographic groups

These examples present a group of plane isometries as an extension of its point group by its
translation lattice inducing the natural action, and state Bieberbach's third theorem in the
plane, up to isomorphism and up to affine conjugation.
-/

@[expose] public section

open AffineIsometryEquiv

namespace MathlibExtTest.Geometry.Euclidean.Crystallographic.Finiteness

local notation "E²" => EuclideanSpace ℝ (Fin 2)

-- A group of plane isometries is an extension of its point group by its translation lattice,
-- inducing the natural action.
example (Γ : Subgroup (E² ≃ᵃⁱ[ℝ] E²)) :
    (IsLatticePointMatch.refl Γ).extension.conjAct =
      (latticeAction Γ).comp (IsLatticePointMatch.refl Γ).extension.rightHom :=
  (IsLatticePointMatch.refl Γ).extension_conjAct

-- Its kernel consists of the translations by lattice vectors.
example (Γ : Subgroup (E² ≃ᵃⁱ[ℝ] E²)) (v : Multiplicative (translationLattice Γ)) :
    ((IsLatticePointMatch.refl Γ).extension.inl v : E² ≃ᵃⁱ[ℝ] E²) =
      constVAdd ℝ E² ((Multiplicative.toAdd v : translationLattice Γ) : E²) :=
  rfl

-- Bieberbach's third theorem in the plane: finitely many crystallographic groups up to
-- isomorphism.
example : ∃ (k : ℕ) (Γ : Fin k → Subgroup (E² ≃ᵃⁱ[ℝ] E²)), (∀ i, IsCrystallographic (Γ i)) ∧
    ∀ Γ' : Subgroup (E² ≃ᵃⁱ[ℝ] E²), IsCrystallographic Γ' → ∃ i, Nonempty (Γ' ≃* Γ i) :=
  exists_finite_family_mulEquiv

-- Up to conjugation by affine automorphisms of the plane.
example : ∃ (k : ℕ) (Γ : Fin k → Subgroup (E² ≃ᵃⁱ[ℝ] E²)), (∀ i, IsCrystallographic (Γ i)) ∧
    ∀ Γ' : Subgroup (E² ≃ᵃⁱ[ℝ] E²), IsCrystallographic Γ' → ∃ i, ∃ α : E² ≃ᵃ[ℝ] E²,
      ∀ f : E² ≃ᵃ[ℝ] E², (∃ g ∈ Γ i, f = α * g.toAffineEquiv * α⁻¹) ↔
        ∃ h ∈ Γ', f = h.toAffineEquiv :=
  exists_finite_family_affineEquiv_conj

end MathlibExtTest.Geometry.Euclidean.Crystallographic.Finiteness
