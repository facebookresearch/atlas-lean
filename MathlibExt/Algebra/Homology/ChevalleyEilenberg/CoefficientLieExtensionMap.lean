/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.CoefficientLieComplexMap
public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.CoefficientShortComplex

/-!
# Actual coefficient extension diagrams under Lie morphisms

An equivariant Lie/coefficient diagram carries a coefficient extension
over one Lie algebra to an extension over another. The actual native
coefficient chain maps give a morphism between the two CE short
complexes. The coefficient diagram maps are scalar-linear and
equivariant along the supplied Lie map; they need not be coefficient
Lie-module maps over either fixed Lie algebra.
-/

@[expose] public section
noncomputable section

open CategoryTheory
open scoped TensorProduct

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

/-- A scalar-linear coefficient square equivariant along the Lie map gives the actual native CE chain square. -/
theorem coefficientSquare (f₁ : M₁ →ₗ⁅R,L⁆ N₁) (f₂ : M₂ →ₗ⁅R,L'⁆ N₂)
    (a : M₁ →ₗ[R] M₂) (b : N₁ →ₗ[R] N₂)
    (ha : ∀ x m, a ⁅x, m⁆ = ⁅φ x, a m⁆)
    (hb : ∀ x m, b ⁅x, m⁆ = ⁅φ x, b m⁆)
    (hf : b.comp f₁.toLinearMap = f₂.toLinearMap.comp a) :
    complexMap R φ a ha ≫ coefficientComplexMap R L' M₂ f₂ =
      coefficientComplexMap R L M₁ f₁ ≫ complexMap R φ b hb := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro p m
  change (coefficientComplexMap R L' M₂ f₂).f n
    ((complexMap R φ a ha).f n (p ⊗ₜ[R] m)) =
      (complexMap R φ b hb).f n ((coefficientComplexMap R L M₁ f₁).f n (p ⊗ₜ[R] m))
  rw [complexMap_f, degreeMap_tmul, coefficientComplexMap_f_tmul,
    coefficientComplexMap_f_tmul, complexMap_f, degreeMap_tmul]
  have h := LinearMap.congr_fun hf m
  change b (f₁ m) = f₂ (a m) at h
  rw [h]

variable (f₁ : M₁ →ₗ⁅R,L⁆ N₁) (g₁ : N₁ →ₗ⁅R,L⁆ Q₁) (hfg₁ : g₁.comp f₁ = 0)
variable (f₂ : M₂ →ₗ⁅R,L'⁆ N₂) (g₂ : N₂ →ₗ⁅R,L'⁆ Q₂) (hfg₂ : g₂.comp f₂ = 0)
variable (a : M₁ →ₗ[R] M₂) (b : N₁ →ₗ[R] N₂) (c : Q₁ →ₗ[R] Q₂)
variable (ha : ∀ x m, a ⁅x, m⁆ = ⁅φ x, a m⁆)
variable (hb : ∀ x m, b ⁅x, m⁆ = ⁅φ x, b m⁆)
variable (hc : ∀ x m, c ⁅x, m⁆ = ⁅φ x, c m⁆)
variable (hf : b.comp f₁.toLinearMap = f₂.toLinearMap.comp a)
variable (hg : c.comp g₁.toLinearMap = g₂.toLinearMap.comp b)

/-- The actual native CE coefficient extension diagram across the two Lie algebras. -/
def extensionMap : CoefficientSequence.chainShortComplex R L f₁ g₁ hfg₁ ⟶
    CoefficientSequence.chainShortComplex R L' f₂ g₂ hfg₂ where
  τ₁ := complexMap R φ a ha
  τ₂ := complexMap R φ b hb
  τ₃ := complexMap R φ c hc
  comm₁₂ := coefficientSquare R φ f₁ f₂ a b ha hb hf
  comm₂₃ := coefficientSquare R φ g₁ g₂ b c hb hc hg

end ChevalleyEilenberg.CoefficientLieMap
