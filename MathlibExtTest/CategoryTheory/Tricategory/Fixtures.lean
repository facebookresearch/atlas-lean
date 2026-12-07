/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author : @toskua, Avocado
-/
module

public import MathlibExt.CategoryTheory.Tricategory.Basic

/-!
# Shared terminal fixtures

Terminal tricategory fixtures.
-/

namespace CategoryTheory.Tricategory.Fixtures

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Pseudofunctor
open TricategoryStruct TricategoryData TricategoryCells
open scoped Pseudofunctor.StrongTrans

public inductive T0 | mk1 | mk2
public inductive T1 | mk
public inductive T2 | mk

public instance : Category T2 where
  Hom _ _ := PUnit
  id _ := PUnit.unit
  comp := fun _ _ => PUnit.unit
  id_comp := by intros; rfl
  comp_id := by intros; rfl
  assoc := by intros; rfl

public instance : Category T1 where
  Hom _ _ := T2
  id _ := T2.mk
  comp := fun _ _ => T2.mk
  id_comp := by intros; rfl
  comp_id := by intros; rfl
  assoc := by intros; rfl

@[reducible]
public instance : Quiver T0 where Hom _ _ := T1

public instance : CategoryStruct T0 where id _ := T1.mk; comp := fun _ _ => T1.mk

public def iso2 : T2.mk ≅ T2.mk where
  hom := PUnit.unit
  inv := PUnit.unit
  hom_inv_id := rfl
  inv_hom_id := rfl

@[reducible]
public instance terminalBicategory : Bicategory T1 where
  Hom _ _ := T2
  id _ := T2.mk
  comp := fun _ _ => T2.mk
  homCategory _ _ := inferInstance
  whiskerLeft := fun {a b c} f {g h} _ => PUnit.unit
  whiskerRight := fun {a b c} {f g} _ h => PUnit.unit
  associator _ _ _ := Iso.refl _
  leftUnitor _ := iso2
  rightUnitor _ := iso2
  whiskerLeft_id := by intros; rfl
  whiskerLeft_comp := by intros; rfl
  id_whiskerLeft := by intros; rfl
  comp_whiskerLeft := by intros; rfl
  id_whiskerRight := by intros; rfl
  comp_whiskerRight := by intros; rfl
  whiskerRight_id := by intros; rfl
  whiskerRight_comp := by intros; rfl
  whisker_assoc := by intros; rfl
  whisker_exchange := by intros; rfl
  pentagon := by intros; rfl
  triangle := by intros; rfl

@[reducible]
public instance bicategoryHom (a b : T0) : Bicategory (a ⟶ b) :=
  terminalBicategory

/-- Terminal `TricategoryStruct` with all homs terminal. -/
@[reducible]
public instance terminalStruct : TricategoryStruct T0 where
  homBicategory _ _ := terminalBicategory
  id' _ := T1.mk
  comp' :=
    { obj := fun _ => T1.mk
      map := fun _ => T2.mk
      map₂ := fun _ => PUnit.unit
      map₂_id := by intros; rfl
      map₂_comp := by intros; rfl
      mapId := fun _ => Iso.refl _
      mapComp := fun _ _ => Iso.refl _ }

/-- Terminal `TricategoryData` with identity associator/unitors. -/
public instance terminalData : TricategoryData T0 where
  associator := Bicategory.Equivalence.id _
  leftUnitor := Bicategory.Equivalence.id _
  rightUnitor := Bicategory.Equivalence.id _

/-- Terminal `TricategoryCells` with refl modifications. -/
public instance terminalCells : TricategoryCells T0 where
  pentagonator _ _ _ _ := Iso.refl _
  pentagonator_naturality := by intros; rfl
  unitor _ _ := Iso.refl _
  unitor_naturality := by intros; rfl
  leftUnitorComp _ _ := Iso.refl _
  leftUnitorComp_naturality := by intros; rfl
  rightUnitorComp _ _ := Iso.refl _
  rightUnitorComp_naturality := by intros; rfl

/-- Terminal `Tricategory` with trivial axioms. -/
public instance terminalTricategory : Tricategory T0 where
  k5 := by intros; rfl
  unit_left := by intros; rfl
  unit_right := by intros; rfl

end CategoryTheory.Tricategory.Fixtures
