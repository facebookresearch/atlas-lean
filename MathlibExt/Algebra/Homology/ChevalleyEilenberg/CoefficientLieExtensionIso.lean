/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.CoefficientLieComplexIso
public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.CoefficientHomologySequence

/-!
# Transport of coefficient extension hypotheses under equivalences

A commuting diagram of linear coefficient equivalences transfers the zero-composite condition
and gives an isomorphism of the underlying scalar short complexes. It therefore preserves short
exactness. A Lie equivalence preserves flatness of exterior powers; a coefficient equivalence
preserves flatness of the quotient module; linear splittings transport through the short-complex
isomorphism. The two Lie algebras may occupy different universes.
-/

@[expose] public section
noncomputable section

open CategoryTheory

universe u v v' w

namespace ChevalleyEilenberg.CoefficientLieMap

variable (R : Type u) [CommRing R]
variable {L : Type v} [LieRing L] [LieAlgebra R L]
variable {L' : Type v'} [LieRing L'] [LieAlgebra R L']
variable {M₁ N₁ Q₁ M₂ N₂ Q₂ : Type w}
  [AddCommGroup M₁] [Module R M₁] [LieRingModule L M₁] [LieModule R L M₁]
  [AddCommGroup N₁] [Module R N₁] [LieRingModule L N₁] [LieModule R L N₁]
  [AddCommGroup Q₁] [Module R Q₁] [LieRingModule L Q₁] [LieModule R L Q₁]
  [AddCommGroup M₂] [Module R M₂] [LieRingModule L' M₂] [LieModule R L' M₂]
  [AddCommGroup N₂] [Module R N₂] [LieRingModule L' N₂] [LieModule R L' N₂]
  [AddCommGroup Q₂] [Module R Q₂] [LieRingModule L' Q₂] [LieModule R L' Q₂]
variable (f₁ : M₁ →ₗ⁅R,L⁆ N₁) (g₁ : N₁ →ₗ⁅R,L⁆ Q₁) (hfg₁ : g₁.comp f₁ = 0)
variable (f₂ : M₂ →ₗ⁅R,L'⁆ N₂) (g₂ : N₂ →ₗ⁅R,L'⁆ Q₂)
variable (a : M₁ ≃ₗ[R] M₂) (b : N₁ ≃ₗ[R] N₂) (c : Q₁ ≃ₗ[R] Q₂)
variable (hf : b.toLinearMap.comp f₁.toLinearMap = f₂.toLinearMap.comp a.toLinearMap)
variable (hg : c.toLinearMap.comp g₁.toLinearMap = g₂.toLinearMap.comp b.toLinearMap)

/-- A commuting coefficient-equivalence diagram transports the zero-composite condition to the
target.
-/
theorem target_zero_composite : g₂.comp f₂ = 0 := by
  ext q
  obtain ⟨x, rfl⟩ := a.surjective q
  have hfx := LinearMap.congr_fun hf x
  have hgx := LinearMap.congr_fun hg (f₁ x)
  change b (f₁ x) = f₂ (a x) at hfx
  change c (g₁ (f₁ x)) = g₂ (b (f₁ x)) at hgx
  rw [← hfx, ← hgx, show g₁ (f₁ x) = 0 from congrArg (fun h => h x) hfg₁, map_zero]

/-- The isomorphism of scalar short complexes induced by a commuting coefficient-equivalence
diagram.
-/
def sourceExtensionIso : CoefficientSequence.sourceShortComplex R L f₁ g₁ hfg₁ ≅
    CoefficientSequence.sourceShortComplex R L' f₂ g₂
      (target_zero_composite R f₁ g₁ hfg₁ f₂ g₂ a b c hf hg) :=
  ShortComplex.isoMk a.toModuleIso b.toModuleIso c.toModuleIso
    (ModuleCat.hom_ext hf.symm) (ModuleCat.hom_ext hg.symm)

variable (hS₁ : (CoefficientSequence.sourceShortComplex R L f₁ g₁ hfg₁).ShortExact)

/-- Short exactness transports through the coefficient-extension isomorphism. -/
theorem targetShortExact :
    (CoefficientSequence.sourceShortComplex R L' f₂ g₂
      (target_zero_composite R f₁ g₁ hfg₁ f₂ g₂ a b c hf hg)).ShortExact :=
  ShortComplex.shortExact_of_iso (sourceExtensionIso R f₁ g₁ hfg₁ f₂ g₂ a b c hf hg) hS₁

variable (φ : L ≃ₗ⁅R⁆ L')
variable (hT₁ : (∀ n, Module.Flat R (⋀[R]^n L)) ∨ Module.Flat R Q₁ ∨
  Nonempty ((CoefficientSequence.sourceShortComplex R L f₁ g₁ hfg₁).Splitting))

/-- Lie and coefficient equivalences transport the sufficient tensor-exactness hypotheses to the
target extension.
-/
theorem targetTensorHypothesis :
    (∀ n, Module.Flat R (⋀[R]^n L')) ∨ Module.Flat R Q₂ ∨
      Nonempty ((CoefficientSequence.sourceShortComplex R L' f₂ g₂
        (target_zero_composite R f₁ g₁ hfg₁ f₂ g₂ a b c hf hg)).Splitting) := by
  rcases hT₁ with hE | hQ | hsplit
  · apply Or.inl
    intro n
    letI : Module.Flat R (⋀[R]^n L) := hE n
    apply Module.Flat.of_retract (exteriorPower.map n φ.symm.toLinearEquiv.toLinearMap)
      (exteriorPower.map n φ.toLinearEquiv.toLinearMap)
    rw [← exteriorPower.map_comp]
    have hφ : φ.toLinearEquiv.toLinearMap.comp φ.symm.toLinearEquiv.toLinearMap = LinearMap.id := by
      ext x
      exact φ.apply_symm_apply x
    rw [hφ, exteriorPower.map_id]
  · apply Or.inr
    apply Or.inl
    letI : Module.Flat R Q₁ := hQ
    exact Module.Flat.of_linearEquiv c.symm
  · apply Or.inr
    apply Or.inr
    obtain ⟨s⟩ := hsplit
    exact ⟨s.ofIso (sourceExtensionIso R f₁ g₁ hfg₁ f₂ g₂ a b c hf hg)⟩

end ChevalleyEilenberg.CoefficientLieMap
