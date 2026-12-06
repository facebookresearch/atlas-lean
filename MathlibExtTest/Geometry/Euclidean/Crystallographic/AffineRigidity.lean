/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Euclidean.Crystallographic.AffineRigidity
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Tests for the affine rigidity of crystallographic groups

These examples apply, in the plane, the facts that an abelian subgroup of finite index of a
crystallographic group consists of translations, that isomorphisms of crystallographic groups
preserve translations, and that isomorphic crystallographic groups are affinely conjugate, both
pointwise and inside the group of affine automorphisms.
-/

@[expose] public section

open AffineIsometryEquiv

namespace MathlibExtTest.Geometry.Euclidean.Crystallographic.AffineRigidity

local notation "E²" => EuclideanSpace ℝ (Fin 2)

variable {Γ₁ Γ₂ : Subgroup (E² ≃ᵃⁱ[ℝ] E²)} (h₁ : IsCrystallographic Γ₁)
  (h₂ : IsCrystallographic Γ₂) (φ : Γ₁ ≃* Γ₂)

-- The translation subgroup contains every abelian subgroup of finite index.
example {H : Subgroup (E² ≃ᵃⁱ[ℝ] E²)} (hH : H ≤ Γ₁) [(H.subgroupOf Γ₁).FiniteIndex]
    (hcomm : ∀ x ∈ H, ∀ y ∈ H, Commute x y) : H ≤ translationSubgroup Γ₁ :=
  h₁.le_translationSubgroup hH hcomm

include h₁ h₂ in
-- An isomorphism of crystallographic groups sends translations to translations.
example (g : Γ₁) (hg : (g : E² ≃ᵃⁱ[ℝ] E²).linearIsometryEquiv = LinearIsometryEquiv.refl ℝ E²) :
    (φ g : E² ≃ᵃⁱ[ℝ] E²).linearIsometryEquiv = LinearIsometryEquiv.refl ℝ E² :=
  h₁.linearIsometryEquiv_map_eq_refl h₂ φ hg

include h₁ h₂ in
-- Isomorphic crystallographic groups are affinely conjugate.
example : ∃ α : E² ≃ᵃ[ℝ] E², ∀ (g : Γ₁) (x : E²),
    (φ g : E² ≃ᵃⁱ[ℝ] E²) (α x) = α ((g : E² ≃ᵃⁱ[ℝ] E²) x) :=
  h₁.exists_affineEquiv_apply_eq h₂ φ

include h₁ h₂ in
-- In particular every element of `Γ₂` is conjugate to an element of `Γ₁` by one affine map.
example : ∃ α : E² ≃ᵃ[ℝ] E², ∀ h ∈ Γ₂, ∃ g ∈ Γ₁,
    h.toAffineEquiv = α * g.toAffineEquiv * α⁻¹ := by
  obtain ⟨α, hα⟩ := h₁.exists_affineEquiv_conj h₂ φ
  refine ⟨α, fun h hh ↦ ?_⟩
  obtain ⟨g, hg, hgh⟩ := (hα h.toAffineEquiv).2 ⟨h, hh, rfl⟩
  exact ⟨g, hg, hgh⟩

end MathlibExtTest.Geometry.Euclidean.Crystallographic.AffineRigidity
