/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
  Author: @toskua, Avocado
-/
module

public import Mathlib.Algebra.Homology.Monoidal
public import MathlibExt.CategoryTheory.DGSource.CochainBifunctor
public import MathlibExt.CategoryTheory.DGSource.CochainTensorSummands

/-!
# Identity and composition of tensor maps of complexes

For complexes of a shape with tensor signs, the binary tensor map is the map of
the totalized tensor bifunctor. Its identity and simultaneous composition laws
retain the original tensor objects and morphisms. Only the specified source,
intermediate and target tensor complexes are required.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe v u

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [(curriedTensor C).Additive] [∀ Z : C, ((curriedTensor C).obj Z).Additive]

variable {I : Type*} [DecidableEq I] [AddMonoid I]
  {c : ComplexShape I} [c.TensorSigns]

/-- Simultaneous composition in both tensor factors, on the original tensor complexes. -/
@[reassoc]
theorem tensorHom_comp_tensorHom
    {K₁ L₁ M₁ K₂ L₂ M₂ : HomologicalComplex C c}
    [HasTensor K₁ K₂] [HasTensor L₁ L₂] [HasTensor M₁ M₂]
    (f₁ : K₁ ⟶ L₁) (f₂ : L₁ ⟶ M₁) (g₁ : K₂ ⟶ L₂) (g₂ : L₂ ⟶ M₂) :
    tensorHom f₁ g₁ ≫ tensorHom f₂ g₂ =
      tensorHom (f₁ ≫ f₂) (g₁ ≫ g₂) :=
  (mapBifunctorMap_comp (curriedTensor C) c f₁ f₂ g₁ g₂).symm

/-- Tensoring the identity maps gives the identity of the specified tensor complex. -/
@[simp]
theorem tensorHom_id_id (K L : HomologicalComplex C c) [HasTensor K L] :
    tensorHom (𝟙 K) (𝟙 L) = 𝟙 (tensorObj K L) :=
  mapBifunctorMap_id (curriedTensor C) c K L

end HomologicalComplex
