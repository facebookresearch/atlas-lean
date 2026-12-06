/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.SequentialHomotopyLimitNaturality

/-!
# Additivity of the actual inverse-tower homotopy limit

The existing product maps are additive by their native projection formulas.
Both projections of the actual cone map are therefore additive. The native
shift preserves this, so strict tower coefficient maps act additively on
the resulting holim complex and on its native cohomology.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]
  [HasCountableProducts (CochainComplex C ℤ)]

private theorem sequentialProductMap_add
    {A B : ℕᵒᵖ ⥤ CochainComplex C ℤ} (α β : A ⟶ B) :
    sequentialProductMap (α + β) = sequentialProductMap α + sequentialProductMap β := by
  apply Pi.hom_ext
  intro n
  simp only [sequentialProductMap_π, Preadditive.add_comp]
  change Pi.π (fun n => A.obj (Opposite.op n)) n ≫
      (α.app (Opposite.op n) + β.app (Opposite.op n)) = _
  rw [Preadditive.comp_add]

/-- Both actual cone projections preserve sums of strict tower maps. -/
theorem sequentialHomotopyLimitConeMap_add
    {A B : ℕᵒᵖ ⥤ CochainComplex C ℤ} (α β : A ⟶ B) :
    sequentialHomotopyLimitConeMap (α + β) =
      sequentialHomotopyLimitConeMap α + sequentialHomotopyLimitConeMap β := by
  apply HomologicalComplex.hom_ext
  intro i
  apply (mappingCone.ext_to_iff (sequentialDifference B) i (i + 1) rfl _ _).2
  constructor
  · simp only [HomologicalComplex.add_f_apply, Preadditive.add_comp,
      sequentialHomotopyLimitConeMap_first, sequentialProductMap_add,
      Preadditive.comp_add]
  · simp only [HomologicalComplex.add_f_apply, Preadditive.add_comp,
      sequentialHomotopyLimitConeMap_second, sequentialProductMap_add,
      Preadditive.comp_add]

/-- The native additive shift makes actual holim maps additive. -/
theorem sequentialHomotopyLimitMap_add
    {A B : ℕᵒᵖ ⥤ CochainComplex C ℤ} (α β : A ⟶ B) :
    sequentialHomotopyLimitMap (α + β) =
      sequentialHomotopyLimitMap α + sequentialHomotopyLimitMap β := by
  rw [sequentialHomotopyLimitMap, sequentialHomotopyLimitConeMap_add, Functor.map_add]

/-- Additivity is earned from the actual product, cone and shift maps. -/
instance sequentialHomotopyLimitFunctor_additive :
    (sequentialHomotopyLimitFunctor (C := C)).Additive where
  map_add := sequentialHomotopyLimitMap_add

/-- Integer coefficients on strict tower maps give their actual integer action on holim maps. -/
theorem sequentialHomotopyLimitMap_zsmul
    {A B : ℕᵒᵖ ⥤ CochainComplex C ℤ} (r : ℤ) (α : A ⟶ B) :
    sequentialHomotopyLimitMap (r • α) = r • sequentialHomotopyLimitMap α :=
  (sequentialHomotopyLimitFunctor (C := C)).map_zsmul (f := α) (r := r)

end CochainComplex
