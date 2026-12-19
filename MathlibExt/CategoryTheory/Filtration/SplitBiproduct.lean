/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.ComposableArrows.Basic
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import MathlibExt.CategoryTheory.Filtration.FiniteComparison
meta import Mathlib.Tactic.FinCases

/-!
# The two original grades of a split biproduct filtration

The native filtration is the actual chain `0 ⟶ X ⟶ X ⊞ Y`, with structure
maps zero, the first biproduct inclusion and the identity. The two graded
objects are identified with `X` and `Y` by native cokernel isomorphisms.
Their original quotient projections characterize the identifications.

For arbitrary maps on the two summands, the original biproduct map is a
filtered coefficient. Its two graded maps are naturally identified with
the given summand maps. This earns the finite graded comparison hypotheses
from the actual summands, without assuming the underlying map is an Iso.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory.Limits

universe u v

namespace CategoryTheory.FilteredObject.SplitBiproduct

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The first original arrow of the three-level filtration. -/
abbrev lowerArrow : (0 : Fin 3) ⟶ (1 : Fin 3) := homOfLE (by decide)

/-- The second original arrow of the three-level filtration. -/
abbrev upperArrow : (1 : Fin 3) ⟶ (2 : Fin 3) := homOfLE (by decide)

/-- Native composable arrows give the actual zero, first-summand and full levels. -/
def filteredObject (X Y : C) : FilteredObject C (Fin 3) where
  X := X ⊞ Y
  filtration.toMonoOver := ComposableArrows.mk₂
    (show MonoOver.mk (0 : (0 : C) ⟶ X ⊞ Y) ⟶
        MonoOver.mk (biprod.inl : X ⟶ X ⊞ Y) from
      MonoOver.homMk (0 : (0 : C) ⟶ X) (by simp))
    (show MonoOver.mk (biprod.inl : X ⟶ X ⊞ Y) ⟶
        MonoOver.mk (𝟙 (X ⊞ Y)) from
      MonoOver.homMk (biprod.inl : X ⟶ X ⊞ Y) (by simp))

/-- The actual first level is the native zero object. -/
theorem bottom_isZero (X Y : C) : IsZero ((filteredObject X Y).filtration.obj 0) := by
  change IsZero (0 : C)
  exact isZero_zero C

/-- The actual full-level inclusion is the identity. -/
instance top_isIso (X Y : C) : IsIso ((filteredObject X Y).filtration.ι.app 2) := by
  change IsIso (𝟙 (X ⊞ Y))
  infer_instance

/-- The first original transition is zero because its source is zero. -/
theorem lowerStep_eq_zero (X Y : C) :
    (filteredObject X Y).filtration.diagram.map lowerArrow = (0 : (0 : C) ⟶ X) :=
  (bottom_isZero X Y).eq_of_src _ _

/-- The second original transition is the actual first-summand inclusion. -/
theorem upperStep_eq_inl (X Y : C) :
    (filteredObject X Y).filtration.diagram.map upperArrow =
      (biprod.inl : X ⟶ X ⊞ Y) := by
  have h := (filteredObject X Y).filtration.ι.naturality upperArrow
  change (filteredObject X Y).filtration.diagram.map upperArrow ≫ 𝟙 (X ⊞ Y) =
    biprod.inl ≫ 𝟙 (X ⊞ Y) at h
  simpa only [Category.comp_id] using h

/-- The first grade is the native cokernel of the original zero transition. -/
def lowerGradeIso (X Y : C) : gradedPiece lowerArrow (filteredObject X Y) ≅ X :=
  cokernelIsoOfEq (lowerStep_eq_zero X Y) ≪≫ cokernelZeroIsoTarget

/-- The second grade is the native cokernel of the original biproduct inclusion. -/
def upperGradeIso (X Y : C) : gradedPiece upperArrow (filteredObject X Y) ≅ Y :=
  cokernelIsoOfEq (upperStep_eq_inl X Y) ≪≫ cokernelBiprodInlIso

/-- The first native grade chart retains the actual original quotient projection. -/
@[reassoc]
theorem lowerGradeIso_π (X Y : C) :
    cokernel.π ((filteredObject X Y).filtration.diagram.map lowerArrow) ≫
        (lowerGradeIso X Y).hom = 𝟙 X := by
  let e : cokernel (0 : (0 : C) ⟶ X) ≅ X := cokernelZeroIsoTarget
  change cokernel.π _ ≫ ((cokernelIsoOfEq (lowerStep_eq_zero X Y)).hom ≫ e.hom) = _
  rw [← Category.assoc, π_comp_cokernelIsoOfEq_hom]
  change e.inv ≫ e.hom = 𝟙 X
  exact e.inv_hom_id

/-- The second native grade chart retains the actual original quotient projection. -/
@[reassoc]
theorem upperGradeIso_π (X Y : C) :
    cokernel.π ((filteredObject X Y).filtration.diagram.map upperArrow) ≫
        (upperGradeIso X Y).hom = (biprod.snd : X ⊞ Y ⟶ Y) := by
  change cokernel.π _ ≫ ((cokernelIsoOfEq (upperStep_eq_inl X Y)).hom ≫
    (cokernelBiprodInlIso (X := X) (Y := Y)).hom) = _
  rw [← Category.assoc, π_comp_cokernelIsoOfEq_hom]
  exact IsColimit.comp_coconePointUniqueUpToIso_hom
    (cokernelIsCokernel (biprod.inl : X ⟶ X ⊞ Y))
    (biprod.isCokernelInlCokernelFork X Y) WalkingParallelPair.one

/-- The two given summand maps define the original filtered biproduct coefficient. -/
def map {X Y X' Y' : C} (a : X ⟶ X') (b : Y ⟶ Y') :
    filteredObject X Y ⟶ filteredObject X' Y' :=
  FilteredObject.homMk (biprod.map a b)
    (fun i => by
      fin_cases i
      · exact 0
      · exact a
      · exact biprod.map a b)
    (fun i => by
      fin_cases i
      · change (0 : (0 : C) ⟶ (0 : C)) ≫ 0 = 0 ≫ biprod.map a b
        simp
      · change a ≫ (biprod.inl : X' ⟶ X' ⊞ Y') =
          (biprod.inl : X ⟶ X ⊞ Y) ≫ biprod.map a b
        exact (biprod.inl_map a b).symm
      · change biprod.map a b ≫ 𝟙 (X' ⊞ Y') = 𝟙 (X ⊞ Y) ≫ biprod.map a b
        simp only [Category.comp_id, Category.id_comp])

/-- The underlying coefficient is the actual original biproduct map. -/
@[simp]
theorem map_hom {X Y X' Y' : C} (a : X ⟶ X') (b : Y ⟶ Y') :
    (map a b).hom = biprod.map a b := rfl

/-- The first original level coefficient is the given first summand map. -/
@[simp]
theorem map_app_one {X Y X' Y' : C} (a : X ⟶ X') (b : Y ⟶ Y') :
    (map a b).natTrans.app 1 = a := rfl

/-- The full-level coefficient is the original biproduct map. -/
@[simp]
theorem map_app_two {X Y X' Y' : C} (a : X ⟶ X') (b : Y ⟶ Y') :
    (map a b).natTrans.app 2 = biprod.map a b := rfl

/-- The first graded coefficient is naturally the original first summand map. -/
@[reassoc]
theorem lowerGradeIso_naturality {X Y X' Y' : C} (a : X ⟶ X') (b : Y ⟶ Y') :
    gradedPieceMap lowerArrow (map a b) ≫ (lowerGradeIso X' Y').hom =
      (lowerGradeIso X Y).hom ≫ a := by
  apply (cancel_epi (cokernel.π ((filteredObject X Y).filtration.diagram.map lowerArrow))).1
  rw [← Category.assoc, gradedPieceMap_π, Category.assoc, lowerGradeIso_π,
    Category.comp_id, map_app_one, ← Category.assoc, lowerGradeIso_π, Category.id_comp]

/-- The second graded coefficient is naturally the original second summand map. -/
@[reassoc]
theorem upperGradeIso_naturality {X Y X' Y' : C} (a : X ⟶ X') (b : Y ⟶ Y') :
    gradedPieceMap upperArrow (map a b) ≫ (upperGradeIso X' Y').hom =
      (upperGradeIso X Y).hom ≫ b := by
  apply (cancel_epi (cokernel.π ((filteredObject X Y).filtration.diagram.map upperArrow))).1
  rw [← Category.assoc, gradedPieceMap_π, Category.assoc, upperGradeIso_π,
    map_app_two, biprod.map_snd, ← Category.assoc, upperGradeIso_π]

/-- An actual first-summand Iso earns the first graded Iso through the native charts. -/
theorem lowerMap_isIso {X Y X' Y' : C} (a : X ⟶ X') (b : Y ⟶ Y') [IsIso a] :
    IsIso ((gradedPieceFunctor lowerArrow).map (map a b)) := by
  have h : gradedPieceMap lowerArrow (map a b) =
      (lowerGradeIso X Y).hom ≫ a ≫ (lowerGradeIso X' Y').inv := by
    apply (cancel_mono (lowerGradeIso X' Y').hom).1
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, lowerGradeIso_naturality]
  change IsIso (gradedPieceMap lowerArrow (map a b))
  rw [h]
  infer_instance

/-- An actual second-summand Iso earns the second graded Iso through the native charts. -/
theorem upperMap_isIso {X Y X' Y' : C} (a : X ⟶ X') (b : Y ⟶ Y') [IsIso b] :
    IsIso ((gradedPieceFunctor upperArrow).map (map a b)) := by
  have h : gradedPieceMap upperArrow (map a b) =
      (upperGradeIso X Y).hom ≫ b ≫ (upperGradeIso X' Y').inv := by
    apply (cancel_mono (upperGradeIso X' Y').hom).1
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, upperGradeIso_naturality]
  change IsIso (gradedPieceMap upperArrow (map a b))
  rw [h]
  infer_instance

end CategoryTheory.FilteredObject.SplitBiproduct
