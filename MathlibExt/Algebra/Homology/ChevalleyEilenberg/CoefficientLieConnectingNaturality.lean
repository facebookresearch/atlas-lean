/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.CoefficientLieExtensionMap
public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.CoefficientHomologySequence

/-!
# Native CE connecting naturality under Lie morphisms

The actual coefficient extension diagram over a Lie morphism carries
the native connecting map and exact homology segment to the target
Lie algebra. Each extension earns its own required tensor exactness
from flat exterior terms, a flat quotient or native scalar-module
splitting. The proof uses native homology-sequence naturality of the
actual chain diagram, without any output homology comparison premise.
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
variable (φ : L →ₗ⁅R⁆ L')
variable (f₁ : M₁ →ₗ⁅R,L⁆ N₁) (g₁ : N₁ →ₗ⁅R,L⁆ Q₁) (hfg₁ : g₁.comp f₁ = 0)
variable (f₂ : M₂ →ₗ⁅R,L'⁆ N₂) (g₂ : N₂ →ₗ⁅R,L'⁆ Q₂) (hfg₂ : g₂.comp f₂ = 0)
variable (a : M₁ →ₗ[R] M₂) (b : N₁ →ₗ[R] N₂) (c : Q₁ →ₗ[R] Q₂)
variable (ha : ∀ x m, a ⁅x, m⁆ = ⁅φ x, a m⁆)
variable (hb : ∀ x m, b ⁅x, m⁆ = ⁅φ x, b m⁆)
variable (hc : ∀ x m, c ⁅x, m⁆ = ⁅φ x, c m⁆)
variable (hf : b.comp f₁.toLinearMap = f₂.toLinearMap.comp a)
variable (hg : c.comp g₁.toLinearMap = g₂.toLinearMap.comp b)
variable (hS₁ : (CoefficientSequence.sourceShortComplex R L f₁ g₁ hfg₁).ShortExact)
variable (hS₂ : (CoefficientSequence.sourceShortComplex R L' f₂ g₂ hfg₂).ShortExact)
variable (hT₁ : (∀ n, Module.Flat R (⋀[R]^n L)) ∨ Module.Flat R Q₁ ∨
  Nonempty ((CoefficientSequence.sourceShortComplex R L f₁ g₁ hfg₁).Splitting))
variable (hT₂ : (∀ n, Module.Flat R (⋀[R]^n L')) ∨ Module.Flat R Q₂ ∨
  Nonempty ((CoefficientSequence.sourceShortComplex R L' f₂ g₂ hfg₂).Splitting))

/-- The actual Lie/coefficient homology maps commute with the earned native CE connecting maps. -/
@[reassoc] theorem connecting_naturality (n : ℕ) :
    CoefficientSequence.connecting R L f₁ g₁ hfg₁ hS₁ hT₁ n ≫
      HomologicalComplex.homologyMap (complexMap R φ a ha) n =
        HomologicalComplex.homologyMap (complexMap R φ c hc) (n + 1) ≫
          CoefficientSequence.connecting R L' f₂ g₂ hfg₂ hS₂ hT₂ n :=
  HomologicalComplex.HomologySequence.δ_naturality
    (extensionMap R φ f₁ g₁ hfg₁ f₂ g₂ hfg₂ a b c ha hb hc hf hg)
    (CoefficientSequence.earnedShortExact R L f₁ g₁ hfg₁ hS₁ hT₁)
    (CoefficientSequence.earnedShortExact R L' f₂ g₂ hfg₂ hS₂ hT₂) (n + 1) n rfl

/-- The full native exact CE homology segment is transported by the actual Lie/coefficient extension diagram. -/
def segmentMap (n : ℕ) : CoefficientSequence.segment R L f₁ g₁ hfg₁ hS₁ hT₁ n ⟶
    CoefficientSequence.segment R L' f₂ g₂ hfg₂ hS₂ hT₂ n :=
  HomologicalComplex.HomologySequence.mapComposableArrows₅
    (extensionMap R φ f₁ g₁ hfg₁ f₂ g₂ hfg₂ a b c ha hb hc hf hg)
    (CoefficientSequence.earnedShortExact R L f₁ g₁ hfg₁ hS₁ hT₁)
    (CoefficientSequence.earnedShortExact R L' f₂ g₂ hfg₂ hS₂ hT₂) (n + 1) n rfl

end ChevalleyEilenberg.CoefficientLieMap
