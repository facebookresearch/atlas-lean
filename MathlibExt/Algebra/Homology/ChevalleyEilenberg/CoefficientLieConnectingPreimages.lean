/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.CoefficientLieConnectingNaturality
public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.CoefficientLieHomologyNaturality
public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.CoefficientConnectingOne

/-!
# Actual connecting action-preimage transport under Lie maps

The coefficient extension diagram carries a source action preimage
to a target action preimage under the supplied Lie map. The actual
native H₁ map followed by target connecting therefore evaluates to
minus the mapped H₀ coefficient class. The pointwise formula requires
target tensor exactness; its source generator cycle is earned directly
from the source zero composite and action-preimage equation.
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

/-- The actual coefficient inclusion carries an action preimage to the target Lie-action preimage. -/
theorem actionPreimage_transport (x : L) (m : N₁) (q : M₁) (hq : f₁ q = ⁅x, m⁆) :
    f₂ (a q) = ⁅φ x, b m⁆ := by
  have h := LinearMap.congr_fun hf q
  change b (f₁ q) = f₂ (a q) at h
  rw [← h, hq, hb]

variable (hS₂ : (CoefficientSequence.sourceShortComplex R L' f₂ g₂ hfg₂).ShortExact)
variable (hT₂ : (∀ n, Module.Flat R (⋀[R]^n L')) ∨ Module.Flat R Q₂ ∨
  Nonempty ((CoefficientSequence.sourceShortComplex R L' f₂ g₂ hfg₂).Splitting))

/-- Target native connecting after the actual Lie/coefficient H₁ map has the signed mapped action-preimage value. -/
theorem connecting_after_LieMap_preimage (x : L) (m : N₁) (q : M₁)
    (hq : f₁ q = ⁅x, m⁆) :
    CoefficientSequence.connecting R L' f₂ g₂ hfg₂ hS₂ hT₂ 0
      (HomologicalComplex.homologyMap (complexMap R φ c hc) 1
        (CoefficientHomologyOne.classOf R L Q₁ x (g₁ m)
          (CoefficientSequence.actionCycle_of_preimage R L f₁ g₁ hfg₁ x m q hq))) =
            -CoefficientHomologyZero.classOf R L' M₂ (a q) := by
  rw [classOf_one_naturality]
  have hgm := LinearMap.congr_fun hg m
  change c (g₁ m) = g₂ (b m) at hgm
  rw [hgm]
  exact CoefficientSequence.connecting_classOf_preimage R L' f₂ g₂ hfg₂ hS₂ hT₂
    (φ x) (b m) (a q) (actionPreimage_transport R φ f₁ f₂ a b hb hf x m q hq)

end ChevalleyEilenberg.CoefficientLieMap
