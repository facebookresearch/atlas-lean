/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

import MathlibExt.Algebra.Homology.KInjective.HomotopyRightDerivedTriangulated
import MathlibExt.Algebra.Homology.ZeroDifferentialHomology
import MathlibExtTest.Algebra.Homology.KInjective.UnboundedIntegerComplex
import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
import Mathlib.Tactic.NormNum

/-!
# Nonzero diagonal classes through unbounded K-injective derivation

The published input complex has `ℤ × ℤ` in every integer degree and zero
differentials. Its actual diagonal map sends the independently fixed point
`(1, 2)` to `(2, 6)`. Native cycle projection forms the input homology class
before the K-injective resolution or total-derived unit is used.

The resolution arrow and the canonical total right-derived identity homotopy
functor transport those classes through their actual quasi-isomorphism units.
Coordinates are read using the earned cohomology isomorphisms of these units.
The same complex also tests the genuine shift-compatible universal unit and
the image of the distinguished mapping-cone triangle of its diagonal map.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated
open CochainComplex.KInjectiveTests

namespace HomotopyDerivedDiagonalTests

private abbrev C := ModuleCat.{0} ℤ
private abbrev HC := HomotopyCategory C (ComplexShape.up ℤ)

private instance : HasDerivedCategory.{1} C := HasDerivedCategory.standard C

private abbrev K := originalComplex
private abbrev X : HC := (HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj K
private abbrev f : X ⟶ X :=
  (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map diagonalMap
private abbrev H (n : ℤ) : HC ⥤ C :=
  HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) n

private theorem differentials_zero : ∀ i j, K.d i j = 0 := fun _ _ => rfl

private def rawCycle (n : ℤ) : (K.sc n).cycles :=
  ((K.sc n).liftCycles (𝟙 (K.X n))
    (by
      rw [Category.id_comp]
      change K.d n ((ComplexShape.up ℤ).next n) = 0
      exact differentials_zero n ((ComplexShape.up ℤ).next n))).hom rawPoint

private def rawClass (n : ℤ) : K.homology n :=
  (K.sc n).homologyπ.hom (rawCycle n)

private theorem rawClass_eq_classMap (n : ℤ) :
    rawClass n = (HomologicalComplex.zeroDifferentialClassMap K n differentials_zero).hom
      rawPoint := rfl

private def rawHomotopyClass (n : ℤ) : (H n).obj X :=
  (HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) n).inv.app K (rawClass n)

private def originalCoordinates (n : ℤ) : (H n).obj X ≅ K.X n :=
  (HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) n).app K ≪≫
    HomologicalComplex.zeroDifferentialHomologyIso K n differentials_zero

private theorem strict_class_value (n : ℤ) :
    (HomologicalComplex.zeroDifferentialHomologyIso K n differentials_zero).hom.hom
      (rawClass n) = rawPoint := by
  have h := congrArg (fun g : K.X n ⟶ K.X n => g.hom rawPoint)
    (HomologicalComplex.zeroDifferentialClassMap_homologyIso K n differentials_zero)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id,
    LinearMap.id_apply] at h
  rw [rawClass_eq_classMap]
  exact h

private theorem original_class_value (n : ℤ) :
    (originalCoordinates n).hom.hom (rawHomotopyClass n) = rawPoint := by
  have h := ConcreteCategory.congr_hom
    ((HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) n).inv_hom_id_app K)
    (rawClass n)
  change (HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) n).hom.app K
      (rawHomotopyClass n) = rawClass n at h
  change (HomologicalComplex.zeroDifferentialHomologyIso K n differentials_zero).hom.hom
      ((HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) n).hom.app K
        (rawHomotopyClass n)) = rawPoint
  rw [h]
  exact strict_class_value n

private theorem original_coordinates_square (n : ℤ) :
    (H n).map f ≫ (originalCoordinates n).hom =
      (originalCoordinates n).hom ≫ diagonalMap.f n := by
  have h := (HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) n).hom.naturality
    diagonalMap
  change (H n).map f ≫
      (HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) n).hom.app K =
    (HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) n).hom.app K ≫
      HomologicalComplex.homologyMap diagonalMap n at h
  have hz := HomologicalComplex.zeroDifferentialHomologyIso_naturality
    diagonalMap n differentials_zero differentials_zero
  change (H n).map f ≫
      ((HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) n).hom.app K ≫
        (HomologicalComplex.zeroDifferentialHomologyIso K n differentials_zero).hom) =
    ((HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) n).hom.app K ≫
      (HomologicalComplex.zeroDifferentialHomologyIso K n differentials_zero).hom) ≫
        diagonalMap.f n
  rw [← Category.assoc, h, Category.assoc, hz, ← Category.assoc]

private theorem original_diagonal_value (n : ℤ) :
    (originalCoordinates n).hom.hom ((H n).map f (rawHomotopyClass n)) = (2, 6) := by
  have h := ConcreteCategory.congr_hom (original_coordinates_square n) (rawHomotopyClass n)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
  rw [original_class_value] at h
  exact h.trans (diagonalMap_rawPoint n)

private theorem original_class_nonzero (n : ℤ) : rawHomotopyClass n ≠ 0 := by
  intro hz
  have h := original_class_value n
  rw [hz, map_zero] at h
  have hfst := congrArg Prod.fst h
  exact (by norm_num : (0 : ℤ) ≠ 1) hfst

private abbrev model := (HomotopyCategory.KInjectiveResolution.functor C).obj X
private abbrev q : X ⟶ model.obj := (HomotopyCategory.KInjectiveResolution.unit C).app X
private abbrev modelMap : model ⟶ model :=
  (HomotopyCategory.KInjectiveResolution.functor C).map f

private theorem q_mem : HomotopyCategory.KInjectiveResolution.weakEquivalences C q :=
  HomotopyCategory.KInjectiveResolution.unit_mem C X

private abbrev RF : DerivedCategory C ⥤ HC :=
  HomotopyCategory.KInjectiveResolution.totalRightDerived C (𝟭 HC)
private abbrev α : 𝟭 HC ⟶ DerivedCategory.Qh ⋙ RF :=
  HomotopyCategory.KInjectiveResolution.totalRightDerivedUnit C (𝟭 HC)

private instance : RF.IsTriangulated :=
  HomotopyCategory.KInjectiveResolution.totalRightDerived_isTriangulated C (𝟭 HC)

private theorem derived_unit_mem (Y : HC) :
    HomotopyCategory.KInjectiveResolution.weakEquivalences C (α.app Y) := by
  let I := (HomotopyCategory.KInjectiveResolution.functor C).obj Y
  let qY := (HomotopyCategory.KInjectiveResolution.unit C).app Y
  have hqY : HomotopyCategory.KInjectiveResolution.weakEquivalences C qY :=
    HomotopyCategory.KInjectiveResolution.unit_mem C Y
  letI : IsIso (α.app I.obj) :=
    (HomotopyCategory.KInjectiveResolution.derives C (𝟭 HC)).isIso_of_isRightDerivedFunctor α I
  letI : IsIso (DerivedCategory.Qh.map qY) :=
    Localization.inverts DerivedCategory.Qh
      (HomotopyCategory.KInjectiveResolution.weakEquivalences C) qY hqY
  have hsquare := α.naturality qY
  change qY ≫ α.app I.obj = α.app Y ≫ RF.map (DerivedCategory.Qh.map qY) at hsquare
  have hcomp : HomotopyCategory.KInjectiveResolution.weakEquivalences C
      (α.app Y ≫ RF.map (DerivedCategory.Qh.map qY)) := by
    rw [← hsquare]
    exact (HomotopyCategory.KInjectiveResolution.weakEquivalences C).comp_mem _ _ hqY
      (by intro n; infer_instance)
  have hpost : HomotopyCategory.KInjectiveResolution.weakEquivalences C
      (RF.map (DerivedCategory.Qh.map qY)) := by
    intro n
    infer_instance
  exact (HomotopyCategory.KInjectiveResolution.weakEquivalences C).of_postcomp
    (W' := HomotopyCategory.KInjectiveResolution.weakEquivalences C) _ _ hpost hcomp

private def coordinatesOfQI {Y : HC} (u : X ⟶ Y)
    (hu : HomotopyCategory.KInjectiveResolution.weakEquivalences C u) (n : ℤ) :
    (H n).obj Y ≅ K.X n :=
  letI : IsIso ((H n).map u) := hu n
  (asIso ((H n).map u)).symm ≪≫ originalCoordinates n

private theorem map_coordinatesOfQI {Y : HC} (u : X ⟶ Y)
    (hu : HomotopyCategory.KInjectiveResolution.weakEquivalences C u) (n : ℤ) :
    (H n).map u ≫ (coordinatesOfQI u hu n).hom = (originalCoordinates n).hom := by
  letI : IsIso ((H n).map u) := hu n
  change (H n).map u ≫ (inv ((H n).map u) ≫ (originalCoordinates n).hom) =
    (originalCoordinates n).hom
  rw [← Category.assoc, IsIso.hom_inv_id, Category.id_comp]

private theorem transported_class_value {Y : HC} (u : X ⟶ Y)
    (hu : HomotopyCategory.KInjectiveResolution.weakEquivalences C u) (n : ℤ) :
    (coordinatesOfQI u hu n).hom.hom ((H n).map u (rawHomotopyClass n)) = rawPoint := by
  have h := ConcreteCategory.congr_hom (map_coordinatesOfQI u hu n) (rawHomotopyClass n)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
  exact h.trans (original_class_value n)

private theorem transported_coordinates_square {Y : HC} (u : X ⟶ Y)
    (hu : HomotopyCategory.KInjectiveResolution.weakEquivalences C u) (g : Y ⟶ Y)
    (hfg : f ≫ u = u ≫ g) (n : ℤ) :
    (H n).map g ≫ (coordinatesOfQI u hu n).hom =
      (coordinatesOfQI u hu n).hom ≫ diagonalMap.f n := by
  letI : IsIso ((H n).map u) := hu n
  apply (cancel_epi ((H n).map u)).1
  calc
    (H n).map u ≫ ((H n).map g ≫ (coordinatesOfQI u hu n).hom) =
        (H n).map (u ≫ g) ≫ (coordinatesOfQI u hu n).hom := by
          rw [Functor.map_comp, Category.assoc]
    _ = (H n).map (f ≫ u) ≫ (coordinatesOfQI u hu n).hom := by rw [hfg]
    _ = (H n).map f ≫ ((H n).map u ≫ (coordinatesOfQI u hu n).hom) := by
      rw [Functor.map_comp, Category.assoc]
    _ = (H n).map f ≫ (originalCoordinates n).hom := by rw [map_coordinatesOfQI]
    _ = (originalCoordinates n).hom ≫ diagonalMap.f n := original_coordinates_square n
    _ = ((H n).map u ≫ (coordinatesOfQI u hu n).hom) ≫ diagonalMap.f n := by
      rw [map_coordinatesOfQI]
    _ = (H n).map u ≫ ((coordinatesOfQI u hu n).hom ≫ diagonalMap.f n) :=
      Category.assoc _ _ _

private theorem transported_diagonal_value {Y : HC} (u : X ⟶ Y)
    (hu : HomotopyCategory.KInjectiveResolution.weakEquivalences C u) (g : Y ⟶ Y)
    (hfg : f ≫ u = u ≫ g) (n : ℤ) :
    (coordinatesOfQI u hu n).hom.hom
      ((H n).map g ((H n).map u (rawHomotopyClass n))) = (2, 6) := by
  have h := ConcreteCategory.congr_hom (transported_coordinates_square u hu g hfg n)
    ((H n).map u (rawHomotopyClass n))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
  rw [transported_class_value] at h
  exact h.trans (diagonalMap_rawPoint n)

private theorem resolution_square : f ≫ q = q ≫ modelMap.hom :=
  (HomotopyCategory.KInjectiveResolution.unit C).naturality f

private theorem derived_square :
    f ≫ α.app X = α.app X ≫ RF.map (DerivedCategory.Qh.map f) :=
  α.naturality f

private def derivedClass (n : ℤ) : (H n).obj (RF.obj (DerivedCategory.Qh.obj X)) :=
  (H n).map (α.app X) (rawHomotopyClass n)

private theorem derived_class_nonzero (n : ℤ) : derivedClass n ≠ 0 := by
  intro hz
  have h := transported_class_value (α.app X) (derived_unit_mem X) n
  change (coordinatesOfQI (α.app X) (derived_unit_mem X) n).hom.hom (derivedClass n) =
    rawPoint at h
  rw [hz, map_zero] at h
  exact (by norm_num : (0 : ℤ) ≠ 1) (congrArg Prod.fst h)

private def shiftedClass : (H 0).obj (X⟦(1 : ℤ)⟧) :=
  ((H 0).shiftIso (1 : ℤ) 0 1 (by norm_num)).inv.app X (rawHomotopyClass 1)

private theorem shifted_class_nonzero : shiftedClass ≠ 0 := by
  intro hz
  apply original_class_nonzero 1
  have h := ConcreteCategory.congr_hom
    (((H 0).shiftIso (1 : ℤ) 0 1 (by norm_num)).inv_hom_id_app X) (rawHomotopyClass 1)
  change ((H 0).shiftIso (1 : ℤ) 0 1 (by norm_num)).hom.app X shiftedClass =
    rawHomotopyClass 1 at h
  let m : (H 0).obj (X⟦(1 : ℤ)⟧) ⟶ (H 1).obj X :=
    ((H 0).shiftIso (1 : ℤ) 0 1 (by norm_num)).hom.app X
  have hm : m.hom shiftedClass = rawHomotopyClass 1 := h
  have hzero : m.hom 0 = 0 := m.hom.map_zero
  exact hm.symm.trans ((congrArg (fun z => m.hom z) hz).trans hzero)

private theorem shifted_derived_class_nonzero :
    (H 0).map (α.app (X⟦(1 : ℤ)⟧)) shiftedClass ≠ 0 := by
  letI : IsIso ((H 0).map (α.app (X⟦(1 : ℤ)⟧))) := derived_unit_mem _ 0
  intro hz
  apply shifted_class_nonzero
  apply (ModuleCat.mono_iff_injective ((H 0).map (α.app (X⟦(1 : ℤ)⟧)))).1 inferInstance
  simpa only [map_zero] using hz

private theorem unit_shift_component :
    α.app (X⟦(1 : ℤ)⟧) ≫ RF.map ((DerivedCategory.Qh.commShiftIso (1 : ℤ)).hom.app X) ≫
        (RF.commShiftIso (1 : ℤ)).hom.app (DerivedCategory.Qh.obj X) =
      ((𝟭 HC).commShiftIso (1 : ℤ)).hom.app X ≫ (α.app X)⟦(1 : ℤ)⟧' :=
  Functor.IsRightDerivedFunctor.comp_map_commShiftIso_hom_app RF α
    (HomotopyCategory.KInjectiveResolution.weakEquivalences C) ℤ (1 : ℤ) X

private def diagonalTriangle : Triangle HC := CochainComplex.mappingCone.triangleh diagonalMap

private theorem derived_diagonal_triangle :
    RF.mapTriangle.obj (DerivedCategory.Qh.mapTriangle.obj diagonalTriangle) ∈ distTriang HC :=
  RF.map_distinguished _
    (DerivedCategory.Qh.map_distinguished _
      (HomotopyCategory.mappingCone_triangleh_distinguished diagonalMap))

example (n : ℤ) : rawHomotopyClass n ≠ 0 ∧
    (originalCoordinates n).hom.hom ((H n).map f (rawHomotopyClass n)) = (2, 6) :=
  ⟨original_class_nonzero n, original_diagonal_value n⟩

example :
    (coordinatesOfQI q q_mem 0).hom.hom ((H 0).map q (rawHomotopyClass 0)) = (1, 2) ∧
    (coordinatesOfQI q q_mem 0).hom.hom
      ((H 0).map modelMap.hom ((H 0).map q (rawHomotopyClass 0))) = (2, 6) :=
  ⟨transported_class_value q q_mem 0,
    transported_diagonal_value q q_mem modelMap.hom resolution_square 0⟩

example :
    (coordinatesOfQI (α.app X) (derived_unit_mem X) 0).hom.hom (derivedClass 0) = (1, 2) ∧
    (coordinatesOfQI (α.app X) (derived_unit_mem X) 0).hom.hom
      ((H 0).map (RF.map (DerivedCategory.Qh.map f)) (derivedClass 0)) = (2, 6) ∧
    derivedClass 0 ≠ 0 :=
  ⟨transported_class_value (α.app X) (derived_unit_mem X) 0,
    transported_diagonal_value (α.app X) (derived_unit_mem X)
      (RF.map (DerivedCategory.Qh.map f)) derived_square 0,
    derived_class_nonzero 0⟩

example : (H 0).map (RF.map (DerivedCategory.Qh.map f)) (derivedClass 0) ≠ derivedClass 0 := by
  intro he
  have h := transported_diagonal_value (α.app X) (derived_unit_mem X)
    (RF.map (DerivedCategory.Qh.map f)) derived_square 0
  change (coordinatesOfQI (α.app X) (derived_unit_mem X) 0).hom.hom
    ((H 0).map (RF.map (DerivedCategory.Qh.map f)) (derivedClass 0)) = (2, 6) at h
  have hr : (coordinatesOfQI (α.app X) (derived_unit_mem X) 0).hom.hom
      (derivedClass 0) = rawPoint :=
    transported_class_value (α.app X) (derived_unit_mem X) 0
  have hpoint : rawPoint = (2, 6) :=
    hr.symm.trans ((congrArg
      (fun z => (coordinatesOfQI (α.app X) (derived_unit_mem X) 0).hom.hom z) he).symm.trans h)
  exact (by norm_num : (1 : ℤ) ≠ 2) (congrArg Prod.fst hpoint)

example : shiftedClass ≠ 0 ∧
    (H 0).map (α.app (X⟦(1 : ℤ)⟧)) shiftedClass ≠ 0 :=
  ⟨shifted_class_nonzero, shifted_derived_class_nonzero⟩

example :
    α.app (X⟦(1 : ℤ)⟧) ≫ RF.map ((DerivedCategory.Qh.commShiftIso (1 : ℤ)).hom.app X) ≫
        (RF.commShiftIso (1 : ℤ)).hom.app (DerivedCategory.Qh.obj X) =
      ((𝟭 HC).commShiftIso (1 : ℤ)).hom.app X ≫ (α.app X)⟦(1 : ℤ)⟧' :=
  unit_shift_component

example :
    RF.mapTriangle.obj (DerivedCategory.Qh.mapTriangle.obj diagonalTriangle) ∈ distTriang HC :=
  derived_diagonal_triangle

end HomotopyDerivedDiagonalTests
