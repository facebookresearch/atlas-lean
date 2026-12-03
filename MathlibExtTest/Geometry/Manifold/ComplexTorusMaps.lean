/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Manifold.ComplexTorusMaps

/-!
# Tests for holomorphic maps between complex tori

These examples use the maps induced by multiplication by an integer, by translations and by the
constant affine maps, deduce the smoothness of a map out of a torus from that of its lift, show
that a holomorphic self-map of a complex torus fixing `0` is additive and commutes with negation,
and that a holomorphic map is affine on the image of `ℂ`.
-/

@[expose] public section

open scoped Manifold ContDiff

namespace MathlibExtTest.Geometry.Manifold.ComplexTorusMaps

open PeriodPair

variable {L L₁ L₂ : PeriodPair}

-- Multiplication by an integer `n` induces an analytic endomorphism of a complex torus.
example (n : ℤ) : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (mulAddMap (L₁ := L) (L₂ := L) (n : ℂ) 0
    fun w hw ↦ by simpa [zsmul_eq_mul] using L.lattice.smul_mem n hw) :=
  contMDiff_mulAddMap _ _ _

-- Translations of a complex torus are analytic.
example (a : ℂ) : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (mulAddMap (L₁ := L) (L₂ := L) 1 a
    fun w hw ↦ by simpa using hw) :=
  contMDiff_mulAddMap _ _ _

-- Constant maps between complex tori are the maps induced by `z ↦ 0 * z + a`.
example (a : ℂ) : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (mulAddMap (L₁ := L₁) (L₂ := L₂) 0 a
    fun w _ ↦ by simp) ∧
    ∀ q, mulAddMap (L₁ := L₁) (L₂ := L₂) 0 a (fun w _ ↦ by simp) q = Submodule.Quotient.mk a := by
  refine ⟨contMDiff_mulAddMap _ _ _, fun q ↦ ?_⟩
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective L₁.lattice q
  simp

-- A map from a complex torus to `ℂ` whose composite with the quotient map is smooth is smooth.
example {g : ℂ ⧸ L.lattice → ℂ} (hg : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ (g ∘ Submodule.Quotient.mk)) :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ g :=
  contMDiff_of_comp_mk hg

-- A holomorphic self-map of a complex torus fixing `0` is additive and commutes with negation.
example {F : ℂ ⧸ L.lattice → ℂ ⧸ L.lattice} (hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F) (h0 : F 0 = 0)
    (x y : ℂ ⧸ L.lattice) : F (x + y) = F x + F y ∧ F (-x) = -F x := by
  obtain ⟨φ, rfl⟩ := exists_addMonoidHom_eq hF h0
  exact ⟨map_add φ x y, map_neg φ x⟩

-- A holomorphic map between complex tori is affine on the image of `ℂ`.
example {F : ℂ ⧸ L₁.lattice → ℂ ⧸ L₂.lattice} (hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F) :
    ∃ γ a : ℂ, ∀ z, F (Submodule.Quotient.mk z) = Submodule.Quotient.mk (γ * z + a) := by
  obtain ⟨γ, a, h, rfl⟩ := exists_eq_mulAddMap hF
  exact ⟨γ, a, fun z ↦ mulAddMap_mk γ a h z⟩

end MathlibExtTest.Geometry.Manifold.ComplexTorusMaps
