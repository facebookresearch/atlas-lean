/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.ModelCategory.DerivedTensorSourceClosedStructure

/-!
# Currying along an original weak map's formal inverse

The actual inverse in the weak localization need not be represented by an
inverse point-set arrow. This client checks that closed currying agrees
with the original derived internal-Hom parameter map for that inverse.
It assumes neither cofibrancy of the original endpoints nor of the unit.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

universe u v

open CategoryTheory MonoidalCategory HomotopicalAlgebra
open HomotopicalAlgebra.DerivedTensorSource
open scoped MonoidalClosed

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  [MonoidalCategory C] [TensorCriteria C] [SymmetricCategory C] [MonoidalClosed C]
  [IsClosedSymmetricMonoidalModelCategory C]

local notation "γ" => MorphismProperty.Q (weakEquivalences C)
local notation "Ho" => MorphismProperty.Localization (weakEquivalences C)

example (d : GeneratedFunctorialReplacements.Data (C := C))
    {A B : C} (f : A ⟶ B) [WeakEquivalence f] (Y Z : Ho)
    (g : letI : MonoidalCategory Ho := MonoidalHo.monoidalCategory d
      (γ).obj A ⊗ Y ⟶ Z) :
    letI : MonoidalCategory Ho := MonoidalHo.monoidalCategory d
    letI : MonoidalClosed Ho := MonoidalHo.monoidalClosed d
    let e : (γ).obj A ≅ (γ).obj B :=
      Localization.isoOfHom (γ) (weakEquivalences C) f (mem_weakEquivalences f)
    MonoidalClosed.curry ((e.inv ▷ Y) ≫ g) =
      MonoidalClosed.curry g ≫ ((derivedInternalHom d).map e.inv.op).app Z := by
  let _ : MonoidalCategory Ho := MonoidalHo.monoidalCategory d
  let _ : MonoidalClosed Ho := MonoidalHo.monoidalClosed d
  let e : (γ).obj A ≅ (γ).obj B :=
    Localization.isoOfHom (γ) (weakEquivalences C) f (mem_weakEquivalences f)
  change MonoidalClosed.curry ((e.inv ▷ Y) ≫ g) =
    MonoidalClosed.curry g ≫ ((derivedInternalHom d).map e.inv.op).app Z
  rw [← MonoidalClosed.curry_pre_app, MonoidalHo.ihom_pre_eq d e.inv]
  rfl
