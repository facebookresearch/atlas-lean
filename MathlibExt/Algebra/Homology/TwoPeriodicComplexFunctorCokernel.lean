/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.TwoPeriodicComplexFunctor
public import MathlibExt.Algebra.Homology.TwoPeriodicComplexAugmentation
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Functorial cokernel comparison for periodic augmentations

Preservation of the one cokernel diagram at d₁₀ identifies the mapped
quotient with the quotient of the mapped periodic data. The native
cokernel comparison retains the projection, commutes with compatible
data maps, and gives the degree-zero augmentation square for the native
periodic complex comparison. Only the named cokernel diagrams are used.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v u' v'

namespace CategoryTheory.TwoPeriodicComplexData

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {B : Type u'} [Category.{v'} B] [Abelian B]
variable (D : TwoPeriodicComplexData C) (F : C ⥤ B) [F.Additive]
variable [PreservesColimit (parallelPair D.d₁₀ 0) F]

/-- The native cokernel comparison for the particular periodic quotient. -/
def targetFunctorIso : F.obj D.target ≅ (D.functorMap F).target :=
  PreservesCokernel.iso F D.d₁₀

/-- The native comparison retains the original cokernel projection. -/
@[reassoc (attr := simp)]
theorem targetFunctorIso_π : F.map (cokernel.π D.d₁₀) ≫ (D.targetFunctorIso F).hom =
    cokernel.π (F.map D.d₁₀) := PreservesCokernel.π_iso_hom F D.d₁₀

/-- The constructed mapped-complex comparison retains the degree-zero augmentation. -/
@[reassoc]
theorem functorComplexIso_augmentationZero :
    (D.functorComplexIso F).hom.f 0 ≫ (D.functorMap F).augmentationZero =
      F.map D.augmentationZero ≫ (D.targetFunctorIso F).hom := by
  rw [D.functorComplexIso_hom_f, augmentationZero, ← Category.assoc,
    D.functorTermIso_even F 0 (by simp)]
  simp only [augmentationZero, F.map_comp, Category.assoc, D.targetFunctorIso_π]

namespace Hom

variable {D} {E : TwoPeriodicComplexData C}
variable [PreservesColimit (parallelPair E.d₁₀ 0) F]

/-- The native cokernel naturality law on the constructed compatible periodic data map. -/
@[reassoc]
theorem targetFunctorIso_naturality (φ : Hom D E) :
    F.map φ.targetMap ≫ (E.targetFunctorIso F).hom =
      (D.targetFunctorIso F).hom ≫ (φ.functorMap F).targetMap := by
  simpa only [targetFunctorIso, targetMap, Hom.functorMap,
    TwoPeriodicComplexData.functorMap] using
    (preserves_cokernel_iso_comp_cokernel_map (G := F) (f := D.d₁₀)
      E.d₁₀ φ.f₁ φ.f₀ φ.comm₁₀).symm

end Hom
end CategoryTheory.TwoPeriodicComplexData
