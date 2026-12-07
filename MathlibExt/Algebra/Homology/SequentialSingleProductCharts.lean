/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.SingleCoefficient
public import MathlibExt.Algebra.Homology.SequentialHomotopyLimitSingle

/-!
# Literal product charts for native degree-zero towers

The degree-zero object of the actual product of single-degree complexes is
identified with the original product by its native projections and self-degree
charts. The existing product-preserving single functor earns invertibility.

Strict tower maps commute with this chart. For additive coefficients, the
actual complex product comparison followed by the canonical single-degree
coefficient charts is the original coefficient product comparison in degree
zero. No product-preservation premise for the coefficient functor is needed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

namespace CochainComplex.SequentialSingleProductCharts

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [HasCountableProducts C] [HasCountableProducts (CochainComplex C ℤ)]

/-- The actual native single-degree product comparison used by the original
degree-zero tower difference isomorphism. -/
abbrev singleProductIso (A : ℕᵒᵖ ⥤ C) :
    (single C (ComplexShape.up ℤ) 0).obj (sequentialProduct A) ≅
      sequentialProduct (degreeZeroTower A) :=
  PreservesProduct.iso (single C (ComplexShape.up ℤ) 0) (fun n : ℕ => A.obj (op n))

abbrev singleProductZeroIso (A : ℕᵒᵖ ⥤ C) :
    ((single C (ComplexShape.up ℤ) 0).obj (sequentialProduct A)).X 0 ≅
      (sequentialProduct (degreeZeroTower A)).X 0 :=
  (eval C (ComplexShape.up ℤ) 0).mapIso (singleProductIso A)

/-- The chart is defined by the actual product projections and native
self-degree charts of the original coefficient objects. -/
def map (A : ℕᵒᵖ ⥤ C) :
    (sequentialProduct (degreeZeroTower A)).X 0 ⟶ sequentialProduct A :=
  Pi.lift (fun n : ℕ =>
    (Pi.π (fun n : ℕ => (degreeZeroTower A).obj (op n)) n).f 0 ≫
      (singleObjXSelf (ComplexShape.up ℤ) 0 (A.obj (op n))).hom)

@[reassoc]
theorem map_π (A : ℕᵒᵖ ⥤ C) (n : ℕ) :
    map A ≫ Pi.π (fun n : ℕ => A.obj (op n)) n =
      (Pi.π (fun n : ℕ => (degreeZeroTower A).obj (op n)) n).f 0 ≫
        (singleObjXSelf (ComplexShape.up ℤ) 0 (A.obj (op n))).hom :=
  Pi.lift_π _ _

/-- The preserved native product comparison has its original coordinate map. -/
@[reassoc]
theorem singleProductZeroIso_hom_π (A : ℕᵒᵖ ⥤ C) (n : ℕ) :
    (singleProductZeroIso A).hom ≫
        (Pi.π (fun n : ℕ => (degreeZeroTower A).obj (op n)) n).f 0 =
      ((single C (ComplexShape.up ℤ) 0).map
        (Pi.π (fun n : ℕ => A.obj (op n)) n)).f 0 := by
  change ((singleProductIso A).hom ≫
    Pi.π (fun n : ℕ => (degreeZeroTower A).obj (op n)) n).f 0 = _
  rw [PreservesProduct.iso_hom, piComparison_comp_π]

/-- The new projection-defined chart is precisely the original preserved
product comparison followed by the native self-degree chart. -/
@[reassoc]
theorem singleProductZeroIso_hom_map (A : ℕᵒᵖ ⥤ C) :
    (singleProductZeroIso A).hom ≫ map A =
      (singleObjXSelf (ComplexShape.up ℤ) 0 (sequentialProduct A)).hom := by
  apply Pi.hom_ext
  intro n
  rw [Category.assoc, map_π, singleProductZeroIso_hom_π_assoc, single_map_f_self]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

theorem map_eq_original_chart (A : ℕᵒᵖ ⥤ C) :
    map A = (singleProductZeroIso A).inv ≫
      (singleObjXSelf (ComplexShape.up ℤ) 0 (sequentialProduct A)).hom := by
  apply (cancel_epi (singleProductZeroIso A).hom).1
  rw [singleProductZeroIso_hom_map, Iso.hom_inv_id_assoc]

instance map_isIso (A : ℕᵒᵖ ⥤ C) : IsIso (map A) := by
  rw [map_eq_original_chart]
  infer_instance

def iso (A : ℕᵒᵖ ⥤ C) :
    (sequentialProduct (degreeZeroTower A)).X 0 ≅ sequentialProduct A := asIso (map A)

@[simp]
theorem iso_hom (A : ℕᵒᵖ ⥤ C) : (iso A).hom = map A := rfl

/-- Strict tower maps commute with the actual projection-defined product chart. -/
@[reassoc]
theorem map_naturality {A B : ℕᵒᵖ ⥤ C} (a : A ⟶ B) :
    (sequentialProductMap (Functor.whiskerRight a (single C (ComplexShape.up ℤ) 0))).f 0 ≫
        map B = map A ≫ sequentialProductMap a := by
  apply Pi.hom_ext
  intro n
  have hp :
      (sequentialProductMap (Functor.whiskerRight a (single C (ComplexShape.up ℤ) 0))).f 0 ≫
        (Pi.π (fun n : ℕ => (degreeZeroTower B).obj (op n)) n).f 0 =
      (Pi.π (fun n : ℕ => (degreeZeroTower A).obj (op n)) n).f 0 ≫
        ((single C (ComplexShape.up ℤ) 0).map (a.app (op n))).f 0 := by
    simpa only [HomologicalComplex.comp_f] using congrArg (fun t => t.f 0)
      (sequentialProductMap_π (Functor.whiskerRight a (single C (ComplexShape.up ℤ) 0)) n)
  calc
    _ = (sequentialProductMap (Functor.whiskerRight a (single C (ComplexShape.up ℤ) 0))).f 0 ≫
        (Pi.π (fun n : ℕ => (degreeZeroTower B).obj (op n)) n).f 0 ≫
          (singleObjXSelf (ComplexShape.up ℤ) 0 (B.obj (op n))).hom := by
      rw [Category.assoc, map_π]
    _ = (Pi.π (fun n : ℕ => (degreeZeroTower A).obj (op n)) n).f 0 ≫
        (singleObjXSelf (ComplexShape.up ℤ) 0 (A.obj (op n))).hom ≫ a.app (op n) := by
      rw [← Category.assoc, hp, Category.assoc, single_map_f_self]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    _ = map A ≫ Pi.π (fun n : ℕ => A.obj (op n)) n ≫ a.app (op n) := by rw [map_π_assoc]
    _ = _ := by rw [Category.assoc, sequentialProductMap_π]

section Coefficients

variable {D : Type uD} [Category.{vD} D] [Abelian D]
  [HasCountableProducts D] [HasCountableProducts (CochainComplex D ℤ)]
  (F : C ⥤ D) [F.Additive]

/-- The actual coefficient image of the single-degree tower is identified
with the single-degree tower of the original coefficient image. -/
def coefficientTowerIso (A : ℕᵒᵖ ⥤ C) :
    degreeZeroTower A ⋙ F.mapHomologicalComplex (ComplexShape.up ℤ) ≅
      degreeZeroTower (A ⋙ F) :=
  NatIso.ofComponents
    (fun n => SingleCoefficient.iso (ComplexShape.up ℤ) 0 F (A.obj n))
    (fun a => SingleCoefficient.iso_hom_naturality (ComplexShape.up ℤ) 0 F (A.map a))

/-- The component is the native self-degree coefficient comparison. -/
@[simp]
theorem coefficientTowerIso_hom_app (A : ℕᵒᵖ ⥤ C) (n : ℕᵒᵖ) :
    (coefficientTowerIso F A).hom.app n =
      (SingleCoefficient.iso (ComplexShape.up ℤ) 0 F (A.obj n)).hom := rfl

/-- The actual single-degree coefficient tower isomorphisms are natural for
the original strict tower maps. -/
@[reassoc]
theorem coefficientTowerIso_naturality {A B : ℕᵒᵖ ⥤ C} (a : A ⟶ B) :
    Functor.whiskerRight (Functor.whiskerRight a (single C (ComplexShape.up ℤ) 0))
        (F.mapHomologicalComplex (ComplexShape.up ℤ)) ≫ (coefficientTowerIso F B).hom =
      (coefficientTowerIso F A).hom ≫
        Functor.whiskerRight (Functor.whiskerRight a F) (single D (ComplexShape.up ℤ) 0) := by
  ext n
  exact SingleCoefficient.iso_hom_naturality (ComplexShape.up ℤ) 0 F (a.app n)

/-- The actual complex product coefficient comparison, with the actual
single-degree charts, is the original coefficient product comparison. -/
@[reassoc]
theorem coefficient_product_zero (A : ℕᵒᵖ ⥤ C) :
    (piComparison (F.mapHomologicalComplex (ComplexShape.up ℤ))
        (fun n : ℕ => (degreeZeroTower A).obj (op n))).f 0 ≫
      (sequentialProductMap (coefficientTowerIso F A).hom).f 0 ≫ map (A ⋙ F) =
        F.map (map A) ≫ piComparison F (fun n : ℕ => A.obj (op n)) := by
  apply Pi.hom_ext
  intro n
  have hχ : (sequentialProductMap (coefficientTowerIso F A).hom).f 0 ≫
      (Pi.π (fun n : ℕ => (degreeZeroTower (A ⋙ F)).obj (op n)) n).f 0 =
    (Pi.π (fun n : ℕ =>
      (degreeZeroTower A ⋙ F.mapHomologicalComplex (ComplexShape.up ℤ)).obj (op n)) n).f 0 ≫
        ((coefficientTowerIso F A).hom.app (op n)).f 0 := by
    simpa only [HomologicalComplex.comp_f] using congrArg (fun t => t.f 0)
      (sequentialProductMap_π (coefficientTowerIso F A).hom n)
  have hP :
      (piComparison (F.mapHomologicalComplex (ComplexShape.up ℤ))
        (fun n : ℕ => (degreeZeroTower A).obj (op n))).f 0 ≫
      (Pi.π (fun n : ℕ =>
        (degreeZeroTower A ⋙ F.mapHomologicalComplex (ComplexShape.up ℤ)).obj (op n)) n).f 0 =
    F.map ((Pi.π (fun n : ℕ => (degreeZeroTower A).obj (op n)) n).f 0) := by
    simpa only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f] using
      congrArg (fun t => t.f 0)
        (piComparison_comp_π (F.mapHomologicalComplex (ComplexShape.up ℤ))
          (fun n : ℕ => (degreeZeroTower A).obj (op n)) n)
  calc
    _ = (piComparison (F.mapHomologicalComplex (ComplexShape.up ℤ))
        (fun n : ℕ => (degreeZeroTower A).obj (op n))).f 0 ≫
      (sequentialProductMap (coefficientTowerIso F A).hom).f 0 ≫
        (Pi.π (fun n : ℕ => (degreeZeroTower (A ⋙ F)).obj (op n)) n).f 0 ≫
          (singleObjXSelf (ComplexShape.up ℤ) 0 (F.obj (A.obj (op n)))).hom := by
      rw [Category.assoc, map_π]
    _ = (piComparison (F.mapHomologicalComplex (ComplexShape.up ℤ))
        (fun n : ℕ => (degreeZeroTower A).obj (op n))).f 0 ≫
      (Pi.π (fun n : ℕ =>
        (degreeZeroTower A ⋙ F.mapHomologicalComplex (ComplexShape.up ℤ)).obj (op n)) n).f 0 ≫
          F.map (singleObjXSelf (ComplexShape.up ℤ) 0 (A.obj (op n))).hom := by
      calc
        _ = (piComparison (F.mapHomologicalComplex (ComplexShape.up ℤ))
            (fun n : ℕ => (degreeZeroTower A).obj (op n))).f 0 ≫
          ((sequentialProductMap (coefficientTowerIso F A).hom).f 0 ≫
            (Pi.π (fun n : ℕ => (degreeZeroTower (A ⋙ F)).obj (op n)) n).f 0) ≫
              (singleObjXSelf (ComplexShape.up ℤ) 0 (F.obj (A.obj (op n)))).hom := by
          simp only [Category.assoc]
        _ = _ := by
          rw [hχ, Category.assoc, coefficientTowerIso_hom_app,
            SingleCoefficient.iso_hom_f_self]
    _ = F.map ((Pi.π (fun n : ℕ => (degreeZeroTower A).obj (op n)) n).f 0) ≫
        F.map (singleObjXSelf (ComplexShape.up ℤ) 0 (A.obj (op n))).hom := by
      rw [← Category.assoc, hP]
    _ = F.map (map A ≫ Pi.π (fun n : ℕ => A.obj (op n)) n) := by
      rw [map_π, F.map_comp]
    _ = _ := by rw [F.map_comp, Category.assoc, piComparison_comp_π]

end Coefficients

end CochainComplex.SequentialSingleProductCharts
