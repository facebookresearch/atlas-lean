/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.TwoPeriodicComplexAugmentation

/-!
# Projective resolutions from two-object periodic data

Projectivity of the two specified terms and exactness of the two specified
short complexes give a native projective resolution of cokernel d₁₀.
Compatible term maps give native morphisms of these resolutions. The
construction uses these particular projective objects; it requires no
category-wide choice of projective resolutions.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v

namespace CategoryTheory.TwoPeriodicComplexData

variable {C : Type u} [Category.{v} C] [Abelian C]
variable (D : TwoPeriodicComplexData C) [Projective D.P₀] [Projective D.P₁]

/-- Every term is one of the two specified projective objects. -/
instance term_projective (n : ℕ) : Projective (D.term n) := by
  by_cases h : Even n
  · simp only [term, if_pos h]
    infer_instance
  · simp only [term, if_neg h]
    infer_instance

instance complex_projective (n : ℕ) : Projective (D.complex.X n) :=
  D.term_projective n

/-- The native projective resolution with the given alternating terms and quotient augmentation. -/
def projectiveResolution (h₀ : D.evenShortComplex.Exact) (h₁ : D.oddShortComplex.Exact) :
    ProjectiveResolution D.target where
  complex := D.complex
  projective n := D.complex_projective n
  hasHomology _ := inferInstance
  π := D.augmentation
  quasiIso := D.augmentation_quasiIso h₀ h₁

@[simp]
theorem projectiveResolution_complex (h₀ : D.evenShortComplex.Exact)
    (h₁ : D.oddShortComplex.Exact) : (D.projectiveResolution h₀ h₁).complex = D.complex := rfl

@[simp]
theorem projectiveResolution_π (h₀ : D.evenShortComplex.Exact)
    (h₁ : D.oddShortComplex.Exact) : (D.projectiveResolution h₀ h₁).π = D.augmentation := rfl

/-- The resolution's original zero-degree quotient is the native cokernel projection. -/
@[simp]
theorem projectiveResolution_π_zero (h₀ : D.evenShortComplex.Exact)
    (h₁ : D.oddShortComplex.Exact) :
    (D.projectiveResolution h₀ h₁).π.f 0 = D.termIsoZero.hom ≫ cokernel.π D.d₁₀ :=
  D.augmentation_f_zero

namespace Hom

variable {D} {E : TwoPeriodicComplexData C} [Projective E.P₀] [Projective E.P₁]

/-- The constructed compatible pair is a morphism of the native projective resolutions. -/
def projectiveResolutionHom (φ : Hom D E)
    (hD₀ : D.evenShortComplex.Exact) (hD₁ : D.oddShortComplex.Exact)
    (hE₀ : E.evenShortComplex.Exact) (hE₁ : E.oddShortComplex.Exact) :
    ProjectiveResolution.Hom (D.projectiveResolution hD₀ hD₁)
      (E.projectiveResolution hE₀ hE₁) φ.targetMap where
  hom := φ.complexMap
  hom_f_zero_comp_π_f_zero := by
    simpa only [projectiveResolution_π, augmentation_f_zero,
      ChainComplex.single₀_map_f_zero] using
      φ.complexMap_augmentationZero

@[simp]
theorem projectiveResolutionHom_hom (φ : Hom D E)
    (hD₀ : D.evenShortComplex.Exact) (hD₁ : D.oddShortComplex.Exact)
    (hE₀ : E.evenShortComplex.Exact) (hE₁ : E.oddShortComplex.Exact) :
    (φ.projectiveResolutionHom hD₀ hD₁ hE₀ hE₁).hom = φ.complexMap := rfl

end Hom
end CategoryTheory.TwoPeriodicComplexData
