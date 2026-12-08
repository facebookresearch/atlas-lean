/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.CoefficientLieConnectingNaturality
public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.CoefficientLieExtensionIso

/-!
# Connecting maps under Lie and coefficient equivalences

Equivariant Lie and coefficient equivalences identify the coefficient complexes and their
homology. A commuting coefficient-extension diagram transports short exactness and the
sufficient tensor-exactness hypotheses from the source extension to the target. The induced
homology isomorphisms therefore commute with the connecting maps using only the source extension
hypotheses.
-/

@[expose] public section
noncomputable section

open CategoryTheory

universe u v w

namespace ChevalleyEilenberg.CoefficientLieMap

variable (R : Type u) [CommRing R]
variable {L L' : Type v} [LieRing L] [LieAlgebra R L] [LieRing L'] [LieAlgebra R L']
variable {M₁ N₁ Q₁ M₂ N₂ Q₂ : Type w}
  [AddCommGroup M₁] [Module R M₁] [LieRingModule L M₁] [LieModule R L M₁]
  [AddCommGroup N₁] [Module R N₁] [LieRingModule L N₁] [LieModule R L N₁]
  [AddCommGroup Q₁] [Module R Q₁] [LieRingModule L Q₁] [LieModule R L Q₁]
  [AddCommGroup M₂] [Module R M₂] [LieRingModule L' M₂] [LieModule R L' M₂]
  [AddCommGroup N₂] [Module R N₂] [LieRingModule L' N₂] [LieModule R L' N₂]
  [AddCommGroup Q₂] [Module R Q₂] [LieRingModule L' Q₂] [LieModule R L' Q₂]
variable (φ : L ≃ₗ⁅R⁆ L')
variable (f₁ : M₁ →ₗ⁅R,L⁆ N₁) (g₁ : N₁ →ₗ⁅R,L⁆ Q₁) (hfg₁ : g₁.comp f₁ = 0)
variable (f₂ : M₂ →ₗ⁅R,L'⁆ N₂) (g₂ : N₂ →ₗ⁅R,L'⁆ Q₂)
variable (a : M₁ ≃ₗ[R] M₂) (b : N₁ ≃ₗ[R] N₂) (c : Q₁ ≃ₗ[R] Q₂)
variable (ha : ∀ x m, a ⁅x, m⁆ = ⁅φ x, a m⁆)
variable (hb : ∀ x m, b ⁅x, m⁆ = ⁅φ x, b m⁆)
variable (hc : ∀ x m, c ⁅x, m⁆ = ⁅φ x, c m⁆)
variable (hf : b.toLinearMap.comp f₁.toLinearMap = f₂.toLinearMap.comp a.toLinearMap)
variable (hg : c.toLinearMap.comp g₁.toLinearMap = g₂.toLinearMap.comp b.toLinearMap)
variable (hS₁ : (CoefficientSequence.sourceShortComplex R L f₁ g₁ hfg₁).ShortExact)
variable (hT₁ : (∀ n, Module.Flat R (⋀[R]^n L)) ∨ Module.Flat R Q₁ ∨
  Nonempty ((CoefficientSequence.sourceShortComplex R L f₁ g₁ hfg₁).Splitting))

/-- The homology isomorphisms commute with the connecting maps, with target extension hypotheses
transported from the source.
-/
@[reassoc] theorem connectingIso_naturality (n : ℕ) :
    CoefficientSequence.connecting R L f₁ g₁ hfg₁ hS₁ hT₁ n ≫
      (homologyIso R φ a ha n).hom =
        (homologyIso R φ c hc (n + 1)).hom ≫
          CoefficientSequence.connecting R L' f₂ g₂
            (target_zero_composite R f₁ g₁ hfg₁ f₂ g₂ a b c hf hg)
            (targetShortExact R f₁ g₁ hfg₁ f₂ g₂ a b c hf hg hS₁)
            (targetTensorHypothesis R f₁ g₁ hfg₁ f₂ g₂ a b c hf hg φ hT₁) n :=
  connecting_naturality R φ.toLieHom f₁ g₁ hfg₁ f₂ g₂
    (target_zero_composite R f₁ g₁ hfg₁ f₂ g₂ a b c hf hg)
    a.toLinearMap b.toLinearMap c.toLinearMap ha hb hc hf hg hS₁
    (targetShortExact R f₁ g₁ hfg₁ f₂ g₂ a b c hf hg hS₁) hT₁
    (targetTensorHypothesis R f₁ g₁ hfg₁ f₂ g₂ a b c hf hg φ hT₁) n

end ChevalleyEilenberg.CoefficientLieMap
