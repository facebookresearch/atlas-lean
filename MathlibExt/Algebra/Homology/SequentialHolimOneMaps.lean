/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.DegreeZeroFiberMaps
public import MathlibExt.Algebra.Homology.SequentialHolimShiftedCoordinates
public import MathlibExt.Algebra.Homology.SequentialSingleProductCharts
public meta import Lean.Elab.Tactic.Omega

/-!
# Actual H¹ maps of native degree-zero tower homotopy limits

The original fiber-to-holim isomorphism identifies the degree-one chart with
the actual second cone projection followed by the native single-product chart.
The resulting epimorphism from the original product to native H¹ retains the
original difference-cokernel quotient under the published H¹ comparison.

Strict tower maps commute with this actual quotient. Additive coefficient
transport uses the original native cone/product map and the canonical single
coefficient tower isomorphism. Its degree-one chart is the original product
comparison, and exact coefficients give the same quotient equation on native
homology. No equality of desired maps is assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

namespace CochainComplex.NativeSequentialHolimOne

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [HasCountableProducts C] [HasCountableProducts (CochainComplex C ℤ)]

abbrev object (A : ℕᵒᵖ ⥤ C) : CochainComplex C ℤ :=
  sequentialHomotopyLimit (degreeZeroTower A)

/-- The actual native holim map of the original coefficient tower map. -/
abbrev map {A B : ℕᵒᵖ ⥤ C} (a : A ⟶ B) : object A ⟶ object B :=
  sequentialHomotopyLimitMap (Functor.whiskerRight a (single C (ComplexShape.up ℤ) 0))

/-- The original degree-one chart obtained from the published fiber-to-holim isomorphism. -/
def oneIso (A : ℕᵒᵖ ⥤ C) : (object A).X 1 ≅ sequentialProduct A :=
  (eval C (ComplexShape.up ℤ) 1).mapIso (degreeZeroTowerHomotopyLimitIso A).symm ≪≫
    degreeZeroFiberOneIso (sequentialDifference A)

private theorem predecessor : ∀ j : ℤ, ∃ i, (ComplexShape.up ℤ).Rel i j :=
  fun j => ⟨j - 1, by change j - 1 + 1 = j; omega⟩

/-- The original fiber-to-holim map has the actual single-product comparison
in its second native projection. -/
@[reassoc]
theorem originalIso_second (A : ℕᵒᵖ ⥤ C) :
    (degreeZeroTowerHomotopyLimitIso A).hom.f 1 ≫
        sequentialHomotopyLimitSecond (degreeZeroTower A) 1 =
      (mappingCone.snd ((single C (ComplexShape.up ℤ) 0).map
        (sequentialDifference A))).v 0 0 rfl ≫
          (SequentialSingleProductCharts.singleProductZeroIso A).hom := by
  change (homotopyCofiber.mapArrowHom
    ((single C (ComplexShape.up ℤ) 0).map (sequentialDifference A))
    (sequentialDifference (degreeZeroTower A)) predecessor
    (degreeZeroTowerDifferenceIso A).hom).f 0 ≫
      (mappingCone.snd (sequentialDifference (degreeZeroTower A))).v 0 0 rfl = _
  rw [mappingCone.mapArrowHom_second]; rfl

/-- The constructed degree-one chart is the actual second holim projection
followed by the original projection-defined coefficient product chart. -/
@[reassoc]
theorem oneIso_hom_native_projection (A : ℕᵒᵖ ⥤ C) :
    (oneIso A).hom = sequentialHomotopyLimitSecond (degreeZeroTower A) 1 ≫
      SequentialSingleProductCharts.map A := by
  apply (cancel_epi ((eval C (ComplexShape.up ℤ) 1).mapIso
    (degreeZeroTowerHomotopyLimitIso A)).hom).1
  have he : (degreeZeroTowerHomotopyLimitIso A).hom.f 1 ≫
      (degreeZeroTowerHomotopyLimitIso A).inv.f 1 = 𝟙 _ :=
    ((eval C (ComplexShape.up ℤ) 1).mapIso (degreeZeroTowerHomotopyLimitIso A)).hom_inv_id
  change (degreeZeroTowerHomotopyLimitIso A).hom.f 1 ≫
      ((degreeZeroTowerHomotopyLimitIso A).inv.f 1 ≫
        (degreeZeroFiberOneIso (sequentialDifference A)).hom) = _
  rw [← Category.assoc, he, Category.id_comp,
    originalIso_second_assoc, SequentialSingleProductCharts.singleProductZeroIso_hom_map]; rfl

/-- The actual next degree of this holim is zero, so its next differential vanishes. -/
theorem next_zero (A : ℕᵒᵖ ⥤ C) : (object A).d 1 2 = 0 := by
  have hz : IsZero ((object A).X 2) :=
    (Iso.isZero_iff ((eval C (ComplexShape.up ℤ) 2).mapIso
      (degreeZeroTowerHomotopyLimitIso A))).mp
        (isZero_degreeZeroFiber_X (sequentialDifference A) 2 (by omega) (by omega))
  exact hz.eq_of_tgt _ _

/-- The actual product-to-holim-H¹ quotient, through the original native fiber map. -/
def π (A : ℕᵒᵖ ⥤ C) : sequentialProduct A ⟶ (object A).homology 1 :=
  DegreeZeroFiberMaps.π (sequentialDifference A) ≫
    homologyMap (degreeZeroTowerHomotopyLimitIso A).hom 1

instance π_epi (A : ℕᵒᵖ ⥤ C) : Epi (π A) := by
  dsimp only [π]
  infer_instance

/-- Reading the original published H¹ comparison returns precisely the
original sequential difference-cokernel quotient. -/
@[reassoc]
theorem π_concreteIso (A : ℕᵒᵖ ⥤ C) :
    π A ≫ (degreeZeroTowerHolimHomologyOneIso A).hom = sequentialLimOneπ A := by
  have he : homologyMap (degreeZeroTowerHomotopyLimitIso A).hom 1 ≫
      homologyMap (degreeZeroTowerHomotopyLimitIso A).inv 1 = 𝟙 _ :=
    (homologyMapIso (degreeZeroTowerHomotopyLimitIso A) 1).hom_inv_id
  change (DegreeZeroFiberMaps.π (sequentialDifference A) ≫
    homologyMap (degreeZeroTowerHomotopyLimitIso A).hom 1) ≫
      (homologyMap (degreeZeroTowerHomotopyLimitIso A).inv 1 ≫
        (degreeZeroFiberHomologyOneIso (sequentialDifference A)).hom) = _
  calc
    _ = DegreeZeroFiberMaps.π (sequentialDifference A) ≫
        (homologyMap (degreeZeroTowerHomotopyLimitIso A).hom 1 ≫
          homologyMap (degreeZeroTowerHomotopyLimitIso A).inv 1) ≫
            (degreeZeroFiberHomologyOneIso (sequentialDifference A)).hom := by
      simp only [Category.assoc]
    _ = _ := by rw [he, Category.id_comp, DegreeZeroFiberMaps.π_homologyOneIso_hom]; rfl

/-- The same quotient is the actual degree-one object quotient of the actual
holim, after the original degree-one chart. -/
theorem π_native_degree_one (A : ℕᵒᵖ ⥤ C) :
    π A = (oneIso A).inv ≫ NativeHomologyOne.π (object A) (next_zero A) := by
  rw [π, DegreeZeroFiberMaps.π, Category.assoc,
    NativeHomologyOne.π_naturality (DegreeZeroFiberMaps.next_zero (sequentialDifference A))
      (next_zero A) (degreeZeroTowerHomotopyLimitIso A).hom]
  simp only [oneIso, Iso.trans_inv, Functor.mapIso_inv, Iso.symm_inv, Category.assoc]

/-- The actual native tower holim map has the original product map in degree one. -/
@[reassoc]
theorem map_one_chart {A B : ℕᵒᵖ ⥤ C} (a : A ⟶ B) :
    (map a).f 1 ≫ (oneIso B).hom = (oneIso A).hom ≫ sequentialProductMap a := by
  calc
    _ = (map a).f 1 ≫ sequentialHomotopyLimitSecond (degreeZeroTower B) 1 ≫
        SequentialSingleProductCharts.map B := by rw [oneIso_hom_native_projection]
    _ = sequentialHomotopyLimitSecond (degreeZeroTower A) 1 ≫
        (sequentialProductMap (Functor.whiskerRight a (single C (ComplexShape.up ℤ) 0))).f 0 ≫
          SequentialSingleProductCharts.map B := by
      rw [NativeSequentialHolimCoordinates.map_second_assoc]
    _ = sequentialHomotopyLimitSecond (degreeZeroTower A) 1 ≫
        SequentialSingleProductCharts.map A ≫ sequentialProductMap a := by
      rw [SequentialSingleProductCharts.map_naturality]
    _ = _ := by rw [oneIso_hom_native_projection_assoc]

@[reassoc]
theorem one_chart_inv_map {A B : ℕᵒᵖ ⥤ C} (a : A ⟶ B) :
    (oneIso A).inv ≫ (map a).f 1 = sequentialProductMap a ≫ (oneIso B).inv := by
  apply (cancel_mono (oneIso B).hom).1
  rw [Category.assoc, map_one_chart, Iso.inv_hom_id_assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

/-- The actual H¹ map is characterized by the original product map at the native quotient. -/
@[reassoc]
theorem π_map {A B : ℕᵒᵖ ⥤ C} (a : A ⟶ B) :
    π A ≫ homologyMap (map a) 1 = sequentialProductMap a ≫ π B := by
  rw [π_native_degree_one, Category.assoc,
    NativeHomologyOne.π_naturality (next_zero A) (next_zero B) (map a),
    ← Category.assoc, one_chart_inv_map, Category.assoc, ← π_native_degree_one]

/-- The original published H¹/difference-cokernel identification is natural
for the actual native tower holim map. -/
@[reassoc]
theorem concreteIso_naturality {A B : ℕᵒᵖ ⥤ C} (a : A ⟶ B) :
    homologyMap (map a) 1 ≫ (degreeZeroTowerHolimHomologyOneIso B).hom =
      (degreeZeroTowerHolimHomologyOneIso A).hom ≫ sequentialLimOneMap a := by
  apply (cancel_epi (π A)).1
  rw [π_map_assoc, π_concreteIso, π_concreteIso_assoc]
  exact (sequentialLimOneπ_comp_map a).symm

section Coefficients

variable {D : Type uD} [Category.{vD} D] [Abelian D]
  [HasCountableProducts D] [HasCountableProducts (CochainComplex D ℤ)]
  (F : C ⥤ D) [F.Additive]

/-- The original native holim coefficient map, followed by the actual native
holim map of the canonical single-degree coefficient tower isomorphism. -/
def coefficientMap (A : ℕᵒᵖ ⥤ C) :
    (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj (object A) ⟶ object (A ⋙ F) :=
  sequentialHomotopyLimitCoefficientMap F (degreeZeroTower A) ≫
    sequentialHomotopyLimitMap (SequentialSingleProductCharts.coefficientTowerIso F A).hom

/-- The actual coefficient chain map is natural on strict original tower
maps, including its canonical single-degree coefficient tower map. -/
@[reassoc]
theorem coefficientMap_naturality {A B : ℕᵒᵖ ⥤ C} (a : A ⟶ B) :
    (F.mapHomologicalComplex (ComplexShape.up ℤ)).map (map a) ≫ coefficientMap F B =
      coefficientMap F A ≫ map (Functor.whiskerRight a F) := by
  rw [coefficientMap, coefficientMap, ← Category.assoc,
    sequentialHomotopyLimitCoefficientMap_naturality F
      (Functor.whiskerRight a (single C (ComplexShape.up ℤ) 0)),
    Category.assoc, ← sequentialHomotopyLimitMap_comp,
    SequentialSingleProductCharts.coefficientTowerIso_naturality,
    sequentialHomotopyLimitMap_comp, ← Category.assoc]; rfl

/-- The actual coefficient chain map has the original product comparison
in its native degree-one chart. This does not require product preservation. -/
@[reassoc]
theorem coefficientMap_one_chart (A : ℕᵒᵖ ⥤ C) :
    (coefficientMap F A).f 1 ≫ (oneIso (A ⋙ F)).hom =
      F.map (oneIso A).hom ≫ piComparison F (fun n : ℕ => A.obj (op n)) := by
  calc
    _ = (sequentialHomotopyLimitCoefficientMap F (degreeZeroTower A)).f 1 ≫
        (sequentialHomotopyLimitMap
          (SequentialSingleProductCharts.coefficientTowerIso F A).hom).f 1 ≫
        sequentialHomotopyLimitSecond (degreeZeroTower (A ⋙ F)) 1 ≫
          SequentialSingleProductCharts.map (A ⋙ F) := by
      simp only [coefficientMap, HomologicalComplex.comp_f, Category.assoc,
        oneIso_hom_native_projection]
    _ = (sequentialHomotopyLimitCoefficientMap F (degreeZeroTower A)).f 1 ≫
        sequentialHomotopyLimitSecond
          (degreeZeroTower A ⋙ F.mapHomologicalComplex (ComplexShape.up ℤ)) 1 ≫
        (sequentialProductMap
          (SequentialSingleProductCharts.coefficientTowerIso F A).hom).f 0 ≫
          SequentialSingleProductCharts.map (A ⋙ F) := by
      rw [NativeSequentialHolimCoordinates.map_second_assoc]
    _ = F.map (sequentialHomotopyLimitSecond (degreeZeroTower A) 1) ≫
        (piComparison (F.mapHomologicalComplex (ComplexShape.up ℤ))
          (fun n : ℕ => (degreeZeroTower A).obj (op n))).f 0 ≫
        (sequentialProductMap
          (SequentialSingleProductCharts.coefficientTowerIso F A).hom).f 0 ≫
          SequentialSingleProductCharts.map (A ⋙ F) := by
      rw [NativeSequentialHolimCoordinates.coefficient_second_assoc]
    _ = F.map (sequentialHomotopyLimitSecond (degreeZeroTower A) 1) ≫
        F.map (SequentialSingleProductCharts.map A) ≫
          piComparison F (fun n : ℕ => A.obj (op n)) := by
      rw [SequentialSingleProductCharts.coefficient_product_zero]
    _ = _ := by
      rw [← F.map_comp, ← oneIso_hom_native_projection]

variable [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- The map on actual H¹ is the native homology coefficient comparison
followed by homology of the actual native coefficient chain map. -/
def coefficientHomologyMap (A : ℕᵒᵖ ⥤ C) :
    F.obj ((object A).homology 1) ⟶ (object (A ⋙ F)).homology 1 :=
  (NativeCoefficientHomology.iso F (object A) 1).hom ≫
    homologyMap (coefficientMap F A) 1

/-- Naturality of the actual native coefficient homology map follows from
native homology preservation and the actual chain-map square. -/
@[reassoc]
theorem coefficientHomologyMap_naturality {A B : ℕᵒᵖ ⥤ C} (a : A ⟶ B) :
    F.map (homologyMap (map a) 1) ≫ coefficientHomologyMap F B =
      coefficientHomologyMap F A ≫ homologyMap (map (Functor.whiskerRight a F)) 1 := by
  rw [coefficientHomologyMap, coefficientHomologyMap, ← Category.assoc,
    NativeCoefficientHomology.iso_hom_naturality, Category.assoc,
    ← homologyMap_comp, coefficientMap_naturality,
    homologyMap_comp, ← Category.assoc]

/-- The actual inverse degree chart of the coefficient map preserves the
original product comparison. -/
@[reassoc]
theorem inverse_one_chart_coefficient (A : ℕᵒᵖ ⥤ C) :
    F.map (oneIso A).inv ≫ (coefficientMap F A).f 1 =
      piComparison F (fun n : ℕ => A.obj (op n)) ≫ (oneIso (A ⋙ F)).inv := by
  apply (cancel_mono (oneIso (A ⋙ F)).hom).1
  have hi : F.map (oneIso A).inv ≫ F.map (oneIso A).hom = 𝟙 _ :=
    (F.mapIso (oneIso A)).inv_hom_id
  rw [Category.assoc, coefficientMap_one_chart, ← Category.assoc, hi, Category.id_comp,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The actual native coefficient homology map satisfies the original quotient
equation. It is earned from cone/product projections and native homology data. -/
@[reassoc]
theorem map_π_coefficientHomologyMap (A : ℕᵒᵖ ⥤ C) :
    F.map (π A) ≫ coefficientHomologyMap F A =
      piComparison F (fun n : ℕ => A.obj (op n)) ≫ π (A ⋙ F) := by
  rw [π_native_degree_one, coefficientHomologyMap, F.map_comp]
  calc
    _ = F.map (oneIso A).inv ≫
        NativeHomologyOne.π ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj (object A))
          (NativeHomologyOne.mapped_next_zero F (object A) (next_zero A)) ≫
        homologyMap (coefficientMap F A) 1 := by
      rw [Category.assoc, NativeHomologyOne.map_π_iso_hom_assoc]
    _ = F.map (oneIso A).inv ≫ (coefficientMap F A).f 1 ≫
        NativeHomologyOne.π (object (A ⋙ F)) (next_zero (A ⋙ F)) := by
      rw [NativeHomologyOne.π_naturality
        (NativeHomologyOne.mapped_next_zero F (object A) (next_zero A))
        (next_zero (A ⋙ F)) (coefficientMap F A)]
    _ = piComparison F (fun n : ℕ => A.obj (op n)) ≫ (oneIso (A ⋙ F)).inv ≫
        NativeHomologyOne.π (object (A ⋙ F)) (next_zero (A ⋙ F)) := by
      rw [← Category.assoc, inverse_one_chart_coefficient, Category.assoc]
    _ = _ := by rw [← π_native_degree_one]

/-- The actual native coefficient H¹ map agrees with the original coefficient
cokernel comparison under the original published degree-zero holim comparison. -/
@[reassoc]
theorem coefficientHomologyMap_concrete (A : ℕᵒᵖ ⥤ C) :
    coefficientHomologyMap F A ≫ (degreeZeroTowerHolimHomologyOneIso (A ⋙ F)).hom =
      F.map (degreeZeroTowerHolimHomologyOneIso A).hom ≫ sequentialLimOneComparison F A := by
  apply (cancel_epi (F.map (π A))).1
  calc
    _ = piComparison F (fun n : ℕ => A.obj (op n)) ≫ sequentialLimOneπ (A ⋙ F) := by
      rw [map_π_coefficientHomologyMap_assoc, π_concreteIso]
    _ = F.map (sequentialLimOneπ A) ≫ sequentialLimOneComparison F A :=
      (map_sequentialLimOneπ_comp_comparison F A).symm
    _ = _ := by
      rw [← π_concreteIso, F.map_comp, Category.assoc]

end Coefficients

end CochainComplex.NativeSequentialHolimOne
