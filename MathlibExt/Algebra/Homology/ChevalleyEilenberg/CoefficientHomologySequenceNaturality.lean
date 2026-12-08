/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.CoefficientHomologySequence

/-!
# Naturality of the earned CE coefficient homology sequence

An actual commuting diagram of coefficient extensions induces a
native diagram of CE coefficient complexes. The existing native
connecting-map naturality then identifies the resulting square on
the chosen CE homology objects. The entire exact six-object segment
receives the corresponding native morphism of composable arrows.
-/

@[expose] public section
noncomputable section

open CategoryTheory

universe u v w

namespace ChevalleyEilenberg.CoefficientSequence

variable (R : Type u) [CommRing R]
variable (L : Type v) [LieRing L] [LieAlgebra R L]
variable {M₁ N₁ Q₁ M₂ N₂ Q₂ : Type w}
  [AddCommGroup M₁] [Module R M₁] [LieRingModule L M₁] [LieModule R L M₁]
  [AddCommGroup N₁] [Module R N₁] [LieRingModule L N₁] [LieModule R L N₁]
  [AddCommGroup Q₁] [Module R Q₁] [LieRingModule L Q₁] [LieModule R L Q₁]
  [AddCommGroup M₂] [Module R M₂] [LieRingModule L M₂] [LieModule R L M₂]
  [AddCommGroup N₂] [Module R N₂] [LieRingModule L N₂] [LieModule R L N₂]
  [AddCommGroup Q₂] [Module R Q₂] [LieRingModule L Q₂] [LieModule R L Q₂]
variable (f₁ : M₁ →ₗ⁅R,L⁆ N₁) (g₁ : N₁ →ₗ⁅R,L⁆ Q₁) (hfg₁ : g₁.comp f₁ = 0)
variable (f₂ : M₂ →ₗ⁅R,L⁆ N₂) (g₂ : N₂ →ₗ⁅R,L⁆ Q₂) (hfg₂ : g₂.comp f₂ = 0)
variable (a : M₁ →ₗ⁅R,L⁆ M₂) (b : N₁ →ₗ⁅R,L⁆ N₂) (c : Q₁ →ₗ⁅R,L⁆ Q₂)
variable (hf : b.comp f₁ = f₂.comp a) (hg : c.comp g₁ = g₂.comp b)

/-- A commuting coefficient-extension diagram gives the actual native short-complex morphism. -/
def sequenceMap : chainShortComplex R L f₁ g₁ hfg₁ ⟶ chainShortComplex R L f₂ g₂ hfg₂ where
  τ₁ := coefficientComplexMap R L M₁ a
  τ₂ := coefficientComplexMap R L N₁ b
  τ₃ := coefficientComplexMap R L Q₁ c
  comm₁₂ := by
    change coefficientComplexMap R L M₁ a ≫ coefficientComplexMap R L M₂ f₂ =
      coefficientComplexMap R L M₁ f₁ ≫ coefficientComplexMap R L N₁ b
    rw [coefficientComplexMap_comp, coefficientComplexMap_comp]
    exact congrArg (coefficientComplexMap R L M₁) hf.symm
  comm₂₃ := by
    change coefficientComplexMap R L N₁ b ≫ coefficientComplexMap R L N₂ g₂ =
      coefficientComplexMap R L N₁ g₁ ≫ coefficientComplexMap R L Q₁ c
    rw [coefficientComplexMap_comp, coefficientComplexMap_comp]
    exact congrArg (coefficientComplexMap R L N₁) hg.symm

variable (hS₁ : (sourceShortComplex R L f₁ g₁ hfg₁).ShortExact)
variable (hS₂ : (sourceShortComplex R L f₂ g₂ hfg₂).ShortExact)
variable (hT₁ : (∀ n, Module.Flat R (⋀[R]^n L)) ∨ Module.Flat R Q₁ ∨
  Nonempty ((sourceShortComplex R L f₁ g₁ hfg₁).Splitting))
variable (hT₂ : (∀ n, Module.Flat R (⋀[R]^n L)) ∨ Module.Flat R Q₂ ∨
  Nonempty ((sourceShortComplex R L f₂ g₂ hfg₂).Splitting))

/-- The actual coefficient-extension maps commute with the native connecting maps. -/
@[reassoc] theorem connecting_naturality (n : ℕ) :
    connecting R L f₁ g₁ hfg₁ hS₁ hT₁ n ≫
      HomologicalComplex.homologyMap (coefficientComplexMap R L M₁ a) n =
        HomologicalComplex.homologyMap (coefficientComplexMap R L Q₁ c) (n + 1) ≫
          connecting R L f₂ g₂ hfg₂ hS₂ hT₂ n :=
  HomologicalComplex.HomologySequence.δ_naturality
    (sequenceMap R L f₁ g₁ hfg₁ f₂ g₂ hfg₂ a b c hf hg)
    (earnedShortExact R L f₁ g₁ hfg₁ hS₁ hT₁)
    (earnedShortExact R L f₂ g₂ hfg₂ hS₂ hT₂) (n + 1) n rfl

/-- The entire earned CE exact homology segment receives its actual native extension-diagram map. -/
def segmentMap (n : ℕ) : segment R L f₁ g₁ hfg₁ hS₁ hT₁ n ⟶
    segment R L f₂ g₂ hfg₂ hS₂ hT₂ n :=
  HomologicalComplex.HomologySequence.mapComposableArrows₅
    (sequenceMap R L f₁ g₁ hfg₁ f₂ g₂ hfg₂ a b c hf hg)
    (earnedShortExact R L f₁ g₁ hfg₁ hS₁ hT₁)
    (earnedShortExact R L f₂ g₂ hfg₂ hS₂ hT₂) (n + 1) n rfl

end ChevalleyEilenberg.CoefficientSequence
