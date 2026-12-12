/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.TotalComplexSymmetry

/-!
# Naturality of the native total-flip isomorphism

The native signed total-flip isomorphism commutes with every bicomplex
map. Its inverse has the corresponding square. The proof retains the
native total coprojections and the same total-shape symmetry units on
both sides.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace HomologicalComplex₂

variable {C I₁ I₂ J : Type*} [Category* C] [Preadditive C]
  {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂} (c : ComplexShape J)
  [TotalComplexShape c₁ c₂ c] [TotalComplexShape c₂ c₁ c]
  [TotalComplexShapeSymmetry c₁ c₂ c] [DecidableEq J]
  {B B' : HomologicalComplex₂ C c₁ c₂} [B.HasTotal c] [B'.HasTotal c]

/-- The signed total-flip isomorphism preserves the actual total map. -/
@[reassoc]
theorem totalFlipIso_naturality (φ : B ⟶ B') :
    total.map ((flipFunctor C c₁ c₂).map φ) c ≫ (B'.totalFlipIso c).hom =
      (B.totalFlipIso c).hom ≫ total.map φ c := by
  apply HomologicalComplex.hom_ext
  intro j
  apply HomologicalComplex₂.total.hom_ext
  intro i₂ i₁ h
  simp only [HomologicalComplex.comp_f, Category.assoc, ιTotal_map_assoc,
    ιTotal_totalFlipIso_f_hom, ιTotal_totalFlipIso_f_hom_assoc,
    Linear.comp_units_smul, Linear.units_smul_comp, ιTotal_map, flipFunctor]

/-- Let C be preadditive, c₁,c₂,c be complex shapes with compatible total
shapes in both orders and their given total-shape symmetry, and let the
total index have decidable equality. For bicomplexes B,B' with totals
and φ : B → B', the native signed flip comparisons satisfy
Tot(φ) ≫ flipIso_B'.inv = flipIso_B.inv ≫ Tot(flip(φ)). The two maps
retain the same native symmetry units and swapped complex shapes. -/
@[reassoc]
theorem totalFlipIso_inv_naturality (φ : B ⟶ B') :
    total.map φ c ≫ (B'.totalFlipIso c).inv =
      (B.totalFlipIso c).inv ≫ total.map ((flipFunctor C c₁ c₂).map φ) c := by
  apply (cancel_mono (B'.totalFlipIso c).hom).1
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [totalFlipIso_naturality]
  simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]

end HomologicalComplex₂
