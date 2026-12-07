/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module
public import MathlibExt.CategoryTheory.Tricategory.Gray.ToTricategory
public import MathlibExt.CategoryTheory.Monoidal.NonsymmetricBraidedWitness
public import Mathlib.CategoryTheory.Bicategory.SingleObj
import Mathlib.Tactic.Ring
import Batteries.Tactic.Lint

/-!
# An integer Gray-category with a nonidentity tensorator

The hom 2-category is the strict one-object bicategory of the integer
bicharacter witness. Outer whiskering acts identically, and the tensorator is
its bilinear braiding. The resulting full Gray-category has a tensorator of
label one. Its actual Gray-to-tricategory composition pseudofunctor distinguishes
the two placements of the nonzero input 2-cells.
-/

@[expose] public section

namespace CategoryTheory.Tricategory.Examples.IntegerGray
open Bicategory GrayCategoryStruct GrayCategoryOps
open scoped Pseudofunctor.StrongTrans
attribute [local instance] GrayCategoryStruct.homBicategory GrayCategoryStruct.homStrict

/-- Integer-valued 2-cells with integer-labelled endomorphisms. -/
abbrev Cell := NonsymmetricBraidedWitness.Bichar
/-- The one-object hom bicategory of the integer bicharacter witness. -/
abbrev One := MonoidalSingleObj Cell
/-- The single object of the integer Gray-category. -/
structure Obj where

private theorem cell_ext {X Y : Cell} (h : X.val = Y.val) : X = Y :=
  congrArg NonsymmetricBraidedWitness.Bichar.mk h
private theorem hom_ext {X Y : Cell} {f g : X ⟶ Y}
    (h : NonsymmetricBraidedWitness.label f = NonsymmetricBraidedWitness.label g) :
    f = g := by
  apply Prod.ext
  · exact Subsingleton.elim _ _
  · exact h

private theorem label_eqToHom {X Y : Cell} (p : X = Y) :
    NonsymmetricBraidedWitness.label (eqToHom p) = 0 := by
  cases p
  rfl

/-- Use the strict bicategory structure of the integer witness's hom carrier. -/
local instance oneStrict : Bicategory.Strict One where
  id_comp X := cell_ext (zero_add X.val)
  comp_id X := cell_ext (add_zero X.val)
  assoc X Y Z := cell_ext (add_assoc X.val Y.val Z.val)
  leftUnitor_eqToIso := by
    intro a b X
    apply Iso.ext
    apply hom_ext
    have h : MonoidalCategory.tensorObj (C := Cell)
        (NonsymmetricBraidedWitness.Bichar.mk 0) X = X :=
      cell_ext (zero_add X.val)
    exact (label_eqToHom h).symm
  rightUnitor_eqToIso := by
    intro a b X
    apply Iso.ext
    apply hom_ext
    have h : MonoidalCategory.tensorObj (C := Cell)
        X (NonsymmetricBraidedWitness.Bichar.mk 0) = X :=
      cell_ext (add_zero X.val)
    exact (label_eqToHom h).symm
  associator_eqToIso := by
    intro a b c d X Y Z
    apply Iso.ext
    apply hom_ext
    have h : MonoidalCategory.tensorObj (C := Cell)
        (MonoidalCategory.tensorObj (C := Cell) X Y) Z =
        MonoidalCategory.tensorObj (C := Cell) X
          (MonoidalCategory.tensorObj (C := Cell) Y Z) :=
      cell_ext (add_assoc X.val Y.val Z.val)
    exact (label_eqToHom h).symm

/-- The category of objects and one-cells of the integer Gray model. -/
local instance objCategory : Category.{0} Obj where
  Hom _ _ := One
  id _ := MonoidalSingleObj.star Cell
  comp _ _ := MonoidalSingleObj.star Cell
  id_comp f := by cases f; rfl
  comp_id f := by cases f; rfl
  assoc _ _ _ := rfl

/-- The integer Gray-category's object, hom, and outer-whiskering structure. -/
@[instance_reducible]
def grayStruct : GrayCategoryStruct.{0,0,0} Obj where
  toCategory := objCategory
  homBicategory _ _ := inferInstanceAs (Bicategory One)
  homStrict _ _ := oneStrict
  whiskerL := fun {_ _ _} _ {_ _} θ => θ
  whiskerR := fun {_ _ _} {_ _} η _ => η
  whiskerL₃ := fun {_ _ _} _ {_ _} {_ _} Γ => Γ
  whiskerR₃ := fun {_ _ _} {_ _} {_ _} Γ _ => Γ

private theorem one_eqToHom {f g : One} (p : f = g) :
    (eqToHom p : f ⟶ g) = NonsymmetricBraidedWitness.Bichar.mk 0 := by
  cases p
  rfl
private theorem label_whiskerLeft (X : Cell) {Y Z : Cell} (Γ : Y ⟶ Z) :
    NonsymmetricBraidedWitness.label (MonoidalCategory.whiskerLeft X Γ) =
      NonsymmetricBraidedWitness.label Γ :=
  NonsymmetricBraidedWitness.whiskerLeft_snd X Γ
private theorem label_whiskerRight {X Y : Cell} (Γ : X ⟶ Y) (Z : Cell) :
    NonsymmetricBraidedWitness.label (MonoidalCategory.whiskerRight Γ Z) =
      NonsymmetricBraidedWitness.label Γ :=
  NonsymmetricBraidedWitness.whiskerRight_snd Γ Z
private theorem label_associator_hom (X Y Z : Cell) :
    NonsymmetricBraidedWitness.label (MonoidalCategory.associator X Y Z).hom = 0 := rfl
private theorem label_associator_inv (X Y Z : Cell) :
    NonsymmetricBraidedWitness.label (MonoidalCategory.associator X Y Z).inv = 0 := rfl
private theorem label_leftUnitor_hom (X : Cell) :
    NonsymmetricBraidedWitness.label (MonoidalCategory.leftUnitor X).hom = 0 := rfl
private theorem label_leftUnitor_inv (X : Cell) :
    NonsymmetricBraidedWitness.label (MonoidalCategory.leftUnitor X).inv = 0 := rfl
private theorem label_rightUnitor_hom (X : Cell) :
    NonsymmetricBraidedWitness.label (MonoidalCategory.rightUnitor X).hom = 0 := rfl
private theorem label_rightUnitor_inv (X : Cell) :
    NonsymmetricBraidedWitness.label (MonoidalCategory.rightUnitor X).inv = 0 := rfl

section Ops
/-- Use the chosen hom and composition data for the operation proofs. -/
local instance : GrayCategoryStruct Obj := grayStruct

/-- The integer Gray-category's outer-whiskering operations and their laws. -/
@[instance_reducible]
def grayOps : GrayCategoryOps.{0,0,0} Obj where
  toGrayCategoryStruct := grayStruct
  whiskerL₃_id := by intros; rfl
  whiskerL₃_comp := by intros; rfl
  whiskerR₃_id := by intros; rfl
  whiskerR₃_comp := by intros; rfl
  whiskerL_id₂ := by intros; rfl
  whiskerR_id₂ := by intros; rfl
  whiskerL_comp₂ := by intros; rfl
  whiskerR_comp₂ := by intros; rfl
  whiskerL₃_whiskerLeft := by
    intros a b c f g h m θ k l Γ
    apply hom_ext
    change NonsymmetricBraidedWitness.label
        (MonoidalCategory.whiskerLeft (C := Cell) θ Γ) =
      NonsymmetricBraidedWitness.label
        (𝟙 (MonoidalCategory.tensorObj (C := Cell) θ k) ≫
          MonoidalCategory.whiskerLeft (C := Cell) θ Γ ≫
          𝟙 (MonoidalCategory.tensorObj (C := Cell) θ l))
    simp only [NonsymmetricBraidedWitness.label_comp,
      NonsymmetricBraidedWitness.label_id, label_whiskerLeft, zero_add, add_zero]
  whiskerL₃_whiskerRight := by
    intros a b c f g h m θ θ' Γ k
    apply hom_ext
    change NonsymmetricBraidedWitness.label
        (MonoidalCategory.whiskerRight (C := Cell) Γ k) =
      NonsymmetricBraidedWitness.label
        (𝟙 (MonoidalCategory.tensorObj (C := Cell) θ k) ≫
          MonoidalCategory.whiskerRight (C := Cell) Γ k ≫
          𝟙 (MonoidalCategory.tensorObj (C := Cell) θ' k))
    simp only [NonsymmetricBraidedWitness.label_comp,
      NonsymmetricBraidedWitness.label_id, label_whiskerRight, zero_add, add_zero]
  whiskerR₃_whiskerLeft := by
    intros a b c f g m η k l Γ h
    apply hom_ext
    change NonsymmetricBraidedWitness.label
        (MonoidalCategory.whiskerLeft (C := Cell) η Γ) =
      NonsymmetricBraidedWitness.label
        (𝟙 (MonoidalCategory.tensorObj (C := Cell) η k) ≫
          MonoidalCategory.whiskerLeft (C := Cell) η Γ ≫
          𝟙 (MonoidalCategory.tensorObj (C := Cell) η l))
    simp only [NonsymmetricBraidedWitness.label_comp,
      NonsymmetricBraidedWitness.label_id, label_whiskerLeft, zero_add, add_zero]
  whiskerR₃_whiskerRight := by
    intros a b c f g m η η' Γ k h
    apply hom_ext
    change NonsymmetricBraidedWitness.label
        (MonoidalCategory.whiskerRight (C := Cell) Γ k) =
      NonsymmetricBraidedWitness.label
        (𝟙 (MonoidalCategory.tensorObj (C := Cell) η k) ≫
          MonoidalCategory.whiskerRight (C := Cell) Γ k ≫
          𝟙 (MonoidalCategory.tensorObj (C := Cell) η' k))
    simp only [NonsymmetricBraidedWitness.label_comp,
      NonsymmetricBraidedWitness.label_id, label_whiskerRight, zero_add, add_zero]
  id_whiskerL := by
    intros a b g h θ
    cases g
    cases h
    apply cell_ext
    change θ.val = 0 + (θ.val + 0)
    ring
  whiskerR_id := by
    intros a b f g η
    cases f
    cases g
    apply cell_ext
    change η.val = 0 + (η.val + 0)
    ring
  comp_whiskerL := by
    intros a b c d f g h k θ
    apply cell_ext
    change θ.val = 0 + (θ.val + 0)
    ring
  whiskerR_comp := by
    intros a b c d f g η h k
    apply cell_ext
    change η.val = 0 + (η.val + 0)
    ring
  whiskerL_whiskerR := by
    intros a b c d f g h θ k
    apply cell_ext
    change θ.val = 0 + (θ.val + 0)
    ring
  id₁_whiskerL₃ := by
    intros a b g h θ θ' Γ
    cases g
    cases h
    apply hom_ext
    change NonsymmetricBraidedWitness.label Γ =
      NonsymmetricBraidedWitness.label
        (eqToHom _ ≫ MonoidalCategory.whiskerLeft (C := Cell)
          (NonsymmetricBraidedWitness.Bichar.mk 0)
          (MonoidalCategory.whiskerRight (C := Cell) Γ
            (NonsymmetricBraidedWitness.Bichar.mk 0)) ≫ eqToHom _)
    simp only [NonsymmetricBraidedWitness.label_comp,
      label_whiskerLeft, label_whiskerRight]
    erw [label_eqToHom, label_eqToHom]
    simp only [zero_add, add_zero]
  whiskerR₃_id₁ := by
    intros a b f g η η' Γ
    cases f
    cases g
    apply hom_ext
    change NonsymmetricBraidedWitness.label Γ =
      NonsymmetricBraidedWitness.label
        (eqToHom _ ≫ MonoidalCategory.whiskerLeft (C := Cell)
          (NonsymmetricBraidedWitness.Bichar.mk 0)
          (MonoidalCategory.whiskerRight (C := Cell) Γ
            (NonsymmetricBraidedWitness.Bichar.mk 0)) ≫ eqToHom _)
    simp only [NonsymmetricBraidedWitness.label_comp,
      label_whiskerLeft, label_whiskerRight]
    erw [label_eqToHom, label_eqToHom]
    simp only [zero_add, add_zero]
  comp_whiskerL₃ := by
    intros a b c d f g h k θ θ' Γ
    apply hom_ext
    change NonsymmetricBraidedWitness.label Γ =
      NonsymmetricBraidedWitness.label
        (eqToHom _ ≫ MonoidalCategory.whiskerLeft (C := Cell)
          (NonsymmetricBraidedWitness.Bichar.mk 0)
          (MonoidalCategory.whiskerRight (C := Cell) Γ
            (NonsymmetricBraidedWitness.Bichar.mk 0)) ≫ eqToHom _)
    simp only [NonsymmetricBraidedWitness.label_comp,
      label_whiskerLeft, label_whiskerRight]
    erw [label_eqToHom, label_eqToHom]
    simp only [zero_add, add_zero]
  whiskerR₃_comp₁ := by
    intros a b c d f g η η' Γ h k
    apply hom_ext
    change NonsymmetricBraidedWitness.label Γ =
      NonsymmetricBraidedWitness.label
        (eqToHom _ ≫ MonoidalCategory.whiskerLeft (C := Cell)
          (NonsymmetricBraidedWitness.Bichar.mk 0)
          (MonoidalCategory.whiskerRight (C := Cell) Γ
            (NonsymmetricBraidedWitness.Bichar.mk 0)) ≫ eqToHom _)
    simp only [NonsymmetricBraidedWitness.label_comp,
      label_whiskerLeft, label_whiskerRight]
    erw [label_eqToHom, label_eqToHom]
    simp only [zero_add, add_zero]
  whiskerL₃_whiskerR₃ := by
    intros a b c d f g h θ θ' Γ k
    apply hom_ext
    change NonsymmetricBraidedWitness.label Γ =
      NonsymmetricBraidedWitness.label
        (eqToHom _ ≫ MonoidalCategory.whiskerLeft (C := Cell)
          (NonsymmetricBraidedWitness.Bichar.mk 0)
          (MonoidalCategory.whiskerRight (C := Cell) Γ
            (NonsymmetricBraidedWitness.Bichar.mk 0)) ≫ eqToHom _)
    simp only [NonsymmetricBraidedWitness.label_comp,
      label_whiskerLeft, label_whiskerRight]
    erw [label_eqToHom, label_eqToHom]
    simp only [zero_add, add_zero]
end Ops

section Tensorator
/-- Use the chosen whiskering operations for the tensorator proofs. -/
local instance : GrayCategoryOps Obj := grayOps

/-- The full integer Gray-category, with bilinear tensorator. -/
@[instance_reducible]
def grayCategory : GrayCategory.{0,0,0} Obj where
  toGrayCategoryOps := grayOps
  tensorator {a b c} {f f'} {g g'} η θ := BraidedCategory.braiding (C := Cell) η θ
  tensorator_naturality_left {a b c} {f f'} {g g'} {η η'} Γ θ :=
    BraidedCategory.braiding_naturality_left (C := Cell) (X := η) (Y := η') Γ θ
  tensorator_naturality_right {a b c} {f f'} {g g'} η {θ θ'} Δ :=
    BraidedCategory.braiding_naturality_right (C := Cell) η (Y := θ) (Z := θ') Δ
  tensorator_id_left := by
    intros a b c f g g' θ
    apply hom_ext
    change NonsymmetricBraidedWitness.label
        (BraidedCategory.braiding (C := Cell)
          (NonsymmetricBraidedWitness.Bichar.mk 0) θ).hom =
      NonsymmetricBraidedWitness.label
        (MonoidalCategory.whiskerRight (C := Cell) (eqToHom _) θ ≫
          ((MonoidalCategory.leftUnitor (C := Cell) θ).hom ≫
            𝟙 θ ≫ (MonoidalCategory.rightUnitor (C := Cell) θ).inv) ≫
          MonoidalCategory.whiskerLeft (C := Cell) θ (eqToHom _))
    simp only [NonsymmetricBraidedWitness.label_braiding,
      NonsymmetricBraidedWitness.label_comp,
      label_whiskerLeft, label_whiskerRight,
      label_leftUnitor_hom, label_rightUnitor_inv]
    erw [label_eqToHom]
    simp only [zero_mul, add_zero]
  tensorator_id_right := by
    intros a b c f f' η g
    apply hom_ext
    change NonsymmetricBraidedWitness.label
        (BraidedCategory.braiding (C := Cell) η
          (NonsymmetricBraidedWitness.Bichar.mk 0)).hom =
      NonsymmetricBraidedWitness.label
        (MonoidalCategory.whiskerLeft (C := Cell) η (eqToHom _) ≫
          ((MonoidalCategory.rightUnitor (C := Cell) η).hom ≫
            𝟙 η ≫ (MonoidalCategory.leftUnitor (C := Cell) η).inv) ≫
          MonoidalCategory.whiskerRight (C := Cell) (eqToHom _) η)
    simp only [NonsymmetricBraidedWitness.label_braiding,
      NonsymmetricBraidedWitness.label_comp,
      label_whiskerLeft, label_whiskerRight,
      label_rightUnitor_hom, label_leftUnitor_inv]
    erw [label_eqToHom]
    simp only [mul_zero, add_zero]
  tensorator_comp_left := by
    intros a b c f f' f'' g g' η η' θ
    apply hom_ext
    change NonsymmetricBraidedWitness.label
        (BraidedCategory.braiding (C := Cell)
          (MonoidalCategory.tensorObj (C := Cell) η η') θ).hom =
      NonsymmetricBraidedWitness.label
        (MonoidalCategory.whiskerRight (C := Cell) (eqToHom _) θ ≫
          ((MonoidalCategory.associator (C := Cell) η η' θ).hom ≫
            MonoidalCategory.whiskerRight (C := Cell) (𝟙 η)
              (MonoidalCategory.tensorObj (C := Cell) η' θ)) ≫
          MonoidalCategory.whiskerLeft (C := Cell) η
            (BraidedCategory.braiding (C := Cell) η' θ).hom ≫
          (MonoidalCategory.whiskerRight (C := Cell) (𝟙 η)
              (MonoidalCategory.tensorObj (C := Cell) θ η') ≫
            (MonoidalCategory.associator (C := Cell) η θ η').inv) ≫
          MonoidalCategory.whiskerRight (C := Cell)
            (BraidedCategory.braiding (C := Cell) η θ).hom η' ≫
          ((MonoidalCategory.associator (C := Cell) θ η η').hom ≫
            MonoidalCategory.whiskerRight (C := Cell) (𝟙 θ)
              (MonoidalCategory.tensorObj (C := Cell) η η')) ≫
          MonoidalCategory.whiskerLeft (C := Cell) θ (eqToHom _))
    simp only [NonsymmetricBraidedWitness.label_braiding,
      NonsymmetricBraidedWitness.label_comp,
      label_whiskerLeft, label_whiskerRight, label_associator_hom, label_associator_inv]
    erw [label_eqToHom]
    change (_ + _) * _ = _
    ring
  tensorator_comp_right := by
    intros a b c f f' g g' g'' η θ θ'
    apply hom_ext
    change NonsymmetricBraidedWitness.label
        (BraidedCategory.braiding (C := Cell) η
          (MonoidalCategory.tensorObj (C := Cell) θ θ')).hom =
      NonsymmetricBraidedWitness.label
        (MonoidalCategory.whiskerLeft (C := Cell) η (eqToHom _) ≫
          (MonoidalCategory.whiskerRight (C := Cell) (𝟙 η)
              (MonoidalCategory.tensorObj (C := Cell) θ θ') ≫
            (MonoidalCategory.associator (C := Cell) η θ θ').inv) ≫
          MonoidalCategory.whiskerRight (C := Cell)
            (BraidedCategory.braiding (C := Cell) η θ).hom θ' ≫
          ((MonoidalCategory.associator (C := Cell) θ η θ').hom ≫
            MonoidalCategory.whiskerRight (C := Cell) (𝟙 θ)
              (MonoidalCategory.tensorObj (C := Cell) η θ')) ≫
          MonoidalCategory.whiskerLeft (C := Cell) θ
            (BraidedCategory.braiding (C := Cell) η θ').hom ≫
          (MonoidalCategory.whiskerRight (C := Cell) (𝟙 θ)
              (MonoidalCategory.tensorObj (C := Cell) θ' η) ≫
            (MonoidalCategory.associator (C := Cell) θ θ' η).inv) ≫
          MonoidalCategory.whiskerRight (C := Cell) (eqToHom _) η)
    simp only [NonsymmetricBraidedWitness.label_braiding,
      NonsymmetricBraidedWitness.label_comp,
      label_whiskerLeft, label_whiskerRight, label_associator_hom, label_associator_inv]
    erw [label_eqToHom]
    change _ * (_ + _) = _
    ring
  tensorator_whiskerR₃ := by
    intros a b c d f f' g g' η θ k
    apply hom_ext
    change NonsymmetricBraidedWitness.label
        (BraidedCategory.braiding (C := Cell) η θ).hom =
      NonsymmetricBraidedWitness.label
        (eqToHom _ ≫ MonoidalCategory.whiskerLeft (C := Cell)
          (NonsymmetricBraidedWitness.Bichar.mk 0)
          (MonoidalCategory.whiskerRight (C := Cell)
            (BraidedCategory.braiding (C := Cell) η θ).hom
            (NonsymmetricBraidedWitness.Bichar.mk 0)) ≫ eqToHom _)
    simp only [NonsymmetricBraidedWitness.label_comp, label_whiskerLeft,
      label_whiskerRight]
    erw [label_eqToHom, label_eqToHom]
    simp only [zero_add, add_zero]
  tensorator_whiskerR_whiskerL := by
    intros a b c d f f' g h h' η δ
    apply hom_ext
    change NonsymmetricBraidedWitness.label
        (BraidedCategory.braiding (C := Cell) η δ).hom =
      NonsymmetricBraidedWitness.label
        (eqToHom _ ≫ MonoidalCategory.whiskerLeft (C := Cell)
          (NonsymmetricBraidedWitness.Bichar.mk 0)
          (MonoidalCategory.whiskerRight (C := Cell)
            (BraidedCategory.braiding (C := Cell) η δ).hom
            (NonsymmetricBraidedWitness.Bichar.mk 0)) ≫ eqToHom _)
    simp only [NonsymmetricBraidedWitness.label_comp, label_whiskerLeft,
      label_whiskerRight]
    erw [label_eqToHom, label_eqToHom]
    simp only [zero_add, add_zero]
  whiskerL₃_tensorator := by
    intros a b c d f g g' h h' θ δ
    apply hom_ext
    change NonsymmetricBraidedWitness.label
        (BraidedCategory.braiding (C := Cell) θ δ).hom =
      NonsymmetricBraidedWitness.label
        (eqToHom _ ≫ MonoidalCategory.whiskerLeft (C := Cell)
          (NonsymmetricBraidedWitness.Bichar.mk 0)
          (MonoidalCategory.whiskerRight (C := Cell)
            (BraidedCategory.braiding (C := Cell) θ δ).hom
            (NonsymmetricBraidedWitness.Bichar.mk 0)) ≫ eqToHom _)
    simp only [NonsymmetricBraidedWitness.label_comp, label_whiskerLeft,
      label_whiskerRight]
    erw [label_eqToHom, label_eqToHom]
    simp only [zero_add, add_zero]
end Tensorator

section Consumers
/-- Use the complete integer Gray-category for its public semantic clients. -/
local instance : GrayCategory Obj := grayCategory
/-- The unique object. -/
def pt : Obj := ⟨⟩
/-- The unique global 1-cell at the chosen object. -/
def star : pt ⟶ pt := MonoidalSingleObj.star Cell
/-- The 2-cell of value zero. -/
def zeroCell : star ⟶ star := NonsymmetricBraidedWitness.Bichar.mk 0
/-- The 2-cell of value one. -/
def oneCell : star ⟶ star := NonsymmetricBraidedWitness.Bichar.mk 1

/-- The actual full tricategory obtained from the integer Gray-category. -/
@[instance_reducible]
noncomputable def underlyingTricategory : Tricategory.{0,0,0,0} Obj :=
  @GrayCategory.toTricategory Obj grayCategory

/-- The tensorator on two value-one 2-cells has label one. -/
theorem tensorator_one_one_label :
    NonsymmetricBraidedWitness.label
      (GrayCategory.tensorator (B := Obj) (a := pt) (b := pt) (c := pt)
        (f := star) (f' := star) (g := star) (g' := star) oneCell oneCell).hom = 1 := rfl

/-- The tensorator on two value-one 2-cells is not an identity 3-cell. -/
theorem tensorator_one_one_ne_id :
    (GrayCategory.tensorator (B := Obj) (a := pt) (b := pt) (c := pt)
      (f := star) (f' := star) (g := star) (g' := star) oneCell oneCell).hom ≠
      𝟙 (MonoidalCategory.tensorObj oneCell oneCell) := by
  intro h
  have hs := congrArg NonsymmetricBraidedWitness.label h
  change (1 : ℤ) = 0 at hs
  exact (by decide : (1 : ℤ) ≠ 0) hs

/-- The original compositor detects the first placement of the value-one 2-cells. -/
theorem induced_compositor_label :
    let p : (pt ⟶ pt) × (pt ⟶ pt) := (star, star)
    let u : p ⟶ p := (zeroCell, oneCell)
    let v : p ⟶ p := (oneCell, zeroCell)
    NonsymmetricBraidedWitness.label
      ((underlyingTricategory.toTricategoryCells.toTricategoryData.toTricategoryStruct.comp'
        (a := pt) (b := pt) (c := pt)).mapComp (a := p) (b := p) (c := p) u v).hom = 1 := by
  dsimp only
  change NonsymmetricBraidedWitness.label
    (((GrayCategory.toTricategoryStruct Obj).comp' (a := pt) (b := pt) (c := pt)).mapComp
      (a := (star, star)) (b := (star, star)) (c := (star, star))
      ((zeroCell, oneCell) : (star, star) ⟶ (star, star))
      ((oneCell, zeroCell) : (star, star) ⟶ (star, star))).hom = 1
  rw [GrayCategory.toTricategoryStruct_comp_mapComp (B := Obj)
    (a := pt) (b := pt) (c := pt) (p := (star, star)) (q := (star, star)) (r := (star, star))]
  simp only [Iso.trans_hom, Iso.symm_hom,
    Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom]
  all_goals rfl

/-- Reversing the placement changes the original compositor label to zero. -/
theorem reversed_placement_compositor_label :
    let p : (pt ⟶ pt) × (pt ⟶ pt) := (star, star)
    let u : p ⟶ p := (oneCell, zeroCell)
    let v : p ⟶ p := (zeroCell, oneCell)
    NonsymmetricBraidedWitness.label
      ((underlyingTricategory.toTricategoryCells.toTricategoryData.toTricategoryStruct.comp'
        (a := pt) (b := pt) (c := pt)).mapComp (a := p) (b := p) (c := p) u v).hom = 0 := by
  dsimp only
  change NonsymmetricBraidedWitness.label
    (((GrayCategory.toTricategoryStruct Obj).comp' (a := pt) (b := pt) (c := pt)).mapComp
      (a := (star, star)) (b := (star, star)) (c := (star, star))
      ((oneCell, zeroCell) : (star, star) ⟶ (star, star))
      ((zeroCell, oneCell) : (star, star) ⟶ (star, star))).hom = 0
  rw [GrayCategory.toTricategoryStruct_comp_mapComp (B := Obj)
    (a := pt) (b := pt) (c := pt) (p := (star, star)) (q := (star, star)) (r := (star, star))]
  simp only [Iso.trans_hom, Iso.symm_hom,
    Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom]
  all_goals rfl

end Consumers
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← Lean.getEnv
  let targets := #[(``Cell, true), (``One, true), (``pt, true), (``star, true),
    (``zeroCell, true), (``oneCell, true), (``grayStruct, true), (``grayOps, true),
    (``grayCategory, true), (``underlyingTricategory, true),
    (``tensorator_one_one_label, false), (``tensorator_one_one_ne_id, false),
    (``induced_compositor_label, false), (``reversed_placement_compositor_label, false)]
  for (target, isDefinition) in targets do
    let info ← Lean.getConstInfo target
    if Lean.isPrivateName target || info.isUnsafe || info.isPartial || info.type.hasSorry then
      throwError "invalid concrete Gray type"
    match info with
    | .defnInfo v =>
      if !isDefinition || v.value.hasSorry then throwError "invalid concrete Gray definition"
    | .thmInfo v =>
      if isDefinition || v.value.hasSorry then throwError "invalid concrete Gray theorem"
    | _ => throwError "invalid concrete Gray kind"
    if env.isAutoDecl target || env.isProjectionFn target ||
        Lean.Linter.isDeprecated env target ||
        !(← Batteries.Tactic.Lint.shouldBeLinted `unusedArguments target) then
      throwError "concrete Gray target skipped"
    for ax in (← Lean.collectAxioms target) do
      if ![``propext, ``Classical.choice, ``Quot.sound].contains ax then
        throwError "concrete Gray axiom {ax}"
    let linters ← Batteries.Tactic.Lint.getChecks true (some [`unusedArguments]) none
    if linters.size != 1 then throwError "concrete Gray selected count"
    for linter in linters do
      if linter.name != `unusedArguments then throwError "concrete Gray selected name"
    let results ← Batteries.Tactic.Lint.lintCore #[target] linters
    if results.size != 1 then throwError "concrete Gray returned count"
    for (linter, findings) in results do
      if linter.name != `unusedArguments || !findings.isEmpty then
        throwError "concrete Gray returned/findings"
    Lean.logInfo m!"concrete Gray {target}: \
      actual body+type/Std3/no-skip/unusedArguments0"

end CategoryTheory.Tricategory.Examples.IntegerGray
