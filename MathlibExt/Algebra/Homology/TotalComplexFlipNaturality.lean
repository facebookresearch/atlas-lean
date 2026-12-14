/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.TotalComplexSymmetry
public import Mathlib.Algebra.Homology.Additive

/-!
# Naturality of the canonical total-flip comparison

The signed total-flip comparison commutes with every bicomplex morphism.
Its components are signed summand inclusions. Both directions are natural
after any functor on the category of complexes, including an additive
coefficient functor's native mapHomologicalComplex and the unop functor.
Only the two specified totals must exist. The comparisons retain their
original signed inclusions and the maps of both total complexes.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v u' v' w₁ w₂ w

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Preadditive C]
    {I₁ : Type w₁} {I₂ : Type w₂} {J : Type w}
    {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂} (c : ComplexShape J)
    [TotalComplexShape c₁ c₂ c] [TotalComplexShape c₂ c₁ c]
    [TotalComplexShapeSymmetry c₁ c₂ c] [DecidableEq J]
    {K L : HomologicalComplex₂ C c₁ c₂} [K.HasTotal c] [L.HasTotal c]

/-- The native flip map commutes with the original totalized morphism. -/
@[reassoc]
theorem totalFlipIso_hom_naturality (φ : K ⟶ L) :
    total.map ((flipFunctor C c₁ c₂).map φ) c ≫ (L.totalFlipIso c).hom =
      (K.totalFlipIso c).hom ≫ total.map φ c := by
  ext j i₂ i₁ h
  simpa only [HomologicalComplex.comp_f, Category.assoc,
    ιTotal_map_assoc, ιTotal_totalFlipIso_f_hom,
    ιTotal_totalFlipIso_f_hom_assoc, Linear.comp_units_smul,
    Linear.units_smul_comp, ιTotal_map]

/-- The inverse comparison retains the same morphism and index directions. -/
@[reassoc]
theorem totalFlipIso_inv_naturality (φ : K ⟶ L) :
    total.map φ c ≫ (L.totalFlipIso c).inv =
      (K.totalFlipIso c).inv ≫ total.map ((flipFunctor C c₁ c₂).map φ) c := by
  apply (cancel_mono (L.totalFlipIso c).hom).1
  simp only [Category.assoc, totalFlipIso_hom_naturality,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

variable {D : Type u'} [Category.{v'} D]

/-- Applying any functor to the original total-flip square preserves that square. -/
@[reassoc]
theorem totalFlipIso_map_hom_naturality (φ : K ⟶ L)
    (F : HomologicalComplex C c ⥤ D) :
    F.map (total.map ((flipFunctor C c₁ c₂).map φ) c) ≫
        (F.mapIso (L.totalFlipIso c)).hom =
      (F.mapIso (K.totalFlipIso c)).hom ≫ F.map (total.map φ c) := by
  change F.map (total.map ((flipFunctor C c₁ c₂).map φ) c) ≫
      F.map (L.totalFlipIso c).hom =
    F.map (K.totalFlipIso c).hom ≫ F.map (total.map φ c)
  simpa only [Functor.map_comp] using
    congrArg (fun f => F.map f) (totalFlipIso_hom_naturality c φ)

/-- The opposite inverse square gives the unop/product-total direction. -/
@[reassoc]
theorem totalFlipIso_op_map_inv_naturality (φ : K ⟶ L)
    (F : (HomologicalComplex C c)ᵒᵖ ⥤ D) :
    F.map (total.map ((flipFunctor C c₁ c₂).map φ) c).op ≫
        (F.mapIso (K.totalFlipIso c).op).inv =
      (F.mapIso (L.totalFlipIso c).op).inv ≫ F.map (total.map φ c).op := by
  change F.map (total.map ((flipFunctor C c₁ c₂).map φ) c).op ≫
      F.map (K.totalFlipIso c).inv.op =
    F.map (L.totalFlipIso c).inv.op ≫ F.map (total.map φ c).op
  simpa only [op_comp, Functor.map_comp] using
    (congrArg (fun f => F.map f.op) (totalFlipIso_inv_naturality c φ)).symm

end HomologicalComplex₂
