/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.TensorCochainCoherence
public import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# R-linearity of the native homogeneous tensor

In an R-linear preadditive monoidal category whose tensor is R-linear, the
native tensor of homogeneous cochains is R-linear in both variables. The
original integer tensor signs commute with the coefficient scalar. No
realization of the category as modules is required.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v w

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace CategoryTheory.MonoidalLinear

variable {R : Type w} [CommRing R] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear R C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear R C]

/-- Tensoring two morphisms is R-linear in the left variable. -/
theorem smul_tensorHom {X₁ Y₁ X₂ Y₂ : C} (r : R)
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) : (r • f) ⊗ₘ g = r • (f ⊗ₘ g) := by
  simp only [MonoidalCategory.tensorHom_def, MonoidalLinear.smul_whiskerRight,
    MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul]

/-- Tensoring two morphisms is R-linear in the right variable. -/
theorem tensorHom_smul {X₁ Y₁ X₂ Y₂ : C} (r : R)
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) : f ⊗ₘ (r • g) = r • (f ⊗ₘ g) := by
  simp only [MonoidalCategory.tensorHom_def, MonoidalLinear.smul_whiskerRight,
    MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul]

end CategoryTheory.MonoidalLinear

namespace CochainComplex.HomComplex.Cochain

variable {R : Type w} [CommRing R] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear R C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear R C]
  {C₁ C₂ A₁ A₂ : CochainComplex C ℤ}

/-- The native homogeneous tensor is R-linear in its left cochain. -/
theorem tensor_smul_left {m n : ℤ} (r : R) (f : Cochain C₁ A₁ m)
    (g : Cochain C₂ A₂ n) [GradedObject.HasTensor C₁.X C₂.X]
    [GradedObject.HasTensor A₁.X A₂.X] : tensor (r • f) g = r • tensor f g := by
  apply Cochain.ext
  intro k t hkt
  rw [tensor_v, Cochain.smul_v, tensor_v]
  apply HomologicalComplex.mapBifunctor.hom_ext (c := ComplexShape.up ℤ)
  intro i₁ i₂ hii
  have hcomm : ∀ z : (C₁.X i₁ ⊗ C₂.X i₂) ⟶
      (HomologicalComplex.tensorObj A₁ A₂).X t,
      (n * i₁).negOnePow • (r • z) = r • ((n * i₁).negOnePow • z) := by
    intro z
    exact smul_comm _ _ _
  simp only [HomologicalComplex.ι_mapBifunctorDesc, Cochain.smul_v,
    MonoidalLinear.smul_tensorHom, Linear.smul_comp, Linear.comp_smul, hcomm]

/-- The native homogeneous tensor is R-linear in its right cochain. -/
theorem tensor_smul_right {m n : ℤ} (r : R) (f : Cochain C₁ A₁ m)
    (g : Cochain C₂ A₂ n) [GradedObject.HasTensor C₁.X C₂.X]
    [GradedObject.HasTensor A₁.X A₂.X] : tensor f (r • g) = r • tensor f g := by
  apply Cochain.ext
  intro k t hkt
  rw [tensor_v, Cochain.smul_v, tensor_v]
  apply HomologicalComplex.mapBifunctor.hom_ext (c := ComplexShape.up ℤ)
  intro i₁ i₂ hii
  have hcomm : ∀ z : (C₁.X i₁ ⊗ C₂.X i₂) ⟶
      (HomologicalComplex.tensorObj A₁ A₂).X t,
      (n * i₁).negOnePow • (r • z) = r • ((n * i₁).negOnePow • z) := by
    intro z
    exact smul_comm _ _ _
  simp only [HomologicalComplex.ι_mapBifunctorDesc, Cochain.smul_v,
    MonoidalLinear.tensorHom_smul, Linear.smul_comp, Linear.comp_smul, hcomm]

end CochainComplex.HomComplex.Cochain
