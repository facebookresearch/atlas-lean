/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.ZeroDifferentialFamilyMaps

/-!
# Native maps of the varying-degree single product

The actual product map is the native product lift of the original maps
between the single-degree factors. The earned zero-family product chart
commutes with this map through the original single projections.

An additive coefficient functor also preserves this particular product
chart: every degree has exactly one active factor. The comparison is
constructed from the actual zero-family chart and its literal coefficient
map. This requires no preservation of arbitrary countable products by the
coefficient functor, and retains the original maps of the varying factors.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CochainComplex.ZeroDifferentialFamilyProductMaps

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasCountableProducts C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasCountableProducts D]

open ZeroDifferentialFamilyProduct

def factorMap {X Y : ℤ → C} (f : ∀ q, X q ⟶ Y q) (n : ℕ) : factors X n ⟶ factors Y n :=
  (single C (ComplexShape.up ℤ) (degree n)).map (f (degree n))

/-- This is the native product lift of the original factor maps. -/
def productMap {X Y : ℤ → C} (f : ∀ q, X q ⟶ Y q) :
    sequentialProduct (tower X) ⟶ sequentialProduct (tower Y) :=
  Pi.lift (fun n => Pi.π (factors X) n ≫ factorMap f n)

@[reassoc]
theorem productMap_projection {X Y : ℤ → C} (f : ∀ q, X q ⟶ Y q) (n : ℕ) :
    productMap f ≫ Pi.π (factors Y) n = Pi.π (factors X) n ≫ factorMap f n :=
  Pi.lift_comp_π _ _

@[reassoc]
theorem productIso_naturality {X Y : ℤ → C} (f : ∀ q, X q ⟶ Y q) :
    ZeroDifferentialFamily.map f ≫ (productIso Y).hom =
      (productIso X).hom ≫ productMap f := by
  apply Pi.hom_ext
  intro n
  rw [Category.assoc, productIso_hom_projection, Category.assoc,
    productMap_projection, productIso_hom_projection_assoc]
  exact ZeroDifferentialFamily.project_naturality f (degree n)

@[simp]
theorem productMap_id (X : ℤ → C) : productMap (fun q => 𝟙 (X q)) = 𝟙 _ := by
  apply Pi.hom_ext
  intro n
  simp only [productMap_projection, factorMap, Functor.map_id,
    Category.comp_id, Category.id_comp]

@[simp]
theorem productMap_comp {X Y Z : ℤ → C}
    (f : ∀ q, X q ⟶ Y q) (g : ∀ q, Y q ⟶ Z q) :
    productMap (fun q => f q ≫ g q) = productMap f ≫ productMap g := by
  apply Pi.hom_ext
  intro n
  simp only [Category.assoc, productMap_projection, productMap_projection_assoc, factorMap, Functor.map_comp]

variable (F : C ⥤ D) [F.Additive]

/-- The special product comparison is earned without an exact-product
or arbitrary product-preservation hypothesis on the coefficient functor. -/
def coefficientProductIso (X : ℤ → C) :
    (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj (sequentialProduct (tower X)) ≅
      sequentialProduct (tower (fun q => F.obj (X q))) :=
  (F.mapHomologicalComplex (ComplexShape.up ℤ)).mapIso (productIso X).symm ≪≫
    ZeroDifferentialFamilyMaps.coefficientIso F X ≪≫
    productIso (fun q => F.obj (X q))

/-- Its value on the original family chart is the literal additive
coefficient map followed by the target varying-degree product chart. -/
@[reassoc]
theorem coefficientProductIso_value (X : ℤ → C) :
    (F.mapHomologicalComplex (ComplexShape.up ℤ)).map (productIso X).hom ≫
        (coefficientProductIso F X).hom =
      (ZeroDifferentialFamilyMaps.coefficientIso F X).hom ≫
        (productIso (fun q => F.obj (X q))).hom := by
  simp only [coefficientProductIso, Iso.trans_hom, Functor.mapIso_hom,
    Iso.symm_hom, ← Functor.map_comp_assoc, Iso.hom_inv_id, Functor.map_id,
    Category.id_comp]

@[reassoc]
theorem coefficientProductIso_naturality {X Y : ℤ → C} (f : ∀ q, X q ⟶ Y q) :
    (F.mapHomologicalComplex (ComplexShape.up ℤ)).map (productMap f) ≫
        (coefficientProductIso F Y).hom =
      (coefficientProductIso F X).hom ≫ productMap (fun q => F.map (f q)) := by
  apply (cancel_epi ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map (productIso X).hom)).1
  rw [← Functor.map_comp_assoc, ← productIso_naturality, Functor.map_comp,
    Category.assoc, coefficientProductIso_value, coefficientProductIso_value_assoc,
    ZeroDifferentialFamilyMaps.coefficientIso_naturality_assoc,
    productIso_naturality]

end CochainComplex.ZeroDifferentialFamilyProductMaps
