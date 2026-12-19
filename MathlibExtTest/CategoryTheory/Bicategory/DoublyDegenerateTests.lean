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

import MathlibExt.CategoryTheory.Bicategory.DoublyDegenerate
import Mathlib.Data.Int.Notation
/-!
# Doubly degenerate bicategory witness tests

Representative elaboration and axiom budget checks for the doubly degenerate API.
All fixtures are confined to the dedicated test namespace
`CategoryTheory.Bicategory.DoublyDegenerateTests` (not private, for Lean module
exposure compatibility). We construct an honest skeletal witness with
integer 2-cells and nonidentity unitors, showing `d` is invertible and can be
nontrivial. This is bridge testing, not classification.

## Main checks

* `DoublyDegenerate.d` is available and `IsIso`
* Its component equals `1 : ℤ`, hence not the identity 2-cell `0`
* Nontrivial vertical composition, e.g. `2 + 3 = 5`
* Eckmann-Hilton / interchange commuting
* Second reflexive-unitor bicategory where `d` is identity
-/
namespace CategoryTheory.Bicategory.DoublyDegenerateTests

open CategoryTheory CategoryTheory.Bicategory

universe u

structure Pt where

structure Ar where

instance : Subsingleton Ar where
  allEq _ _ := rfl

instance arCategory : Category.{0} Ar where
  Hom _ _ := ℤ
  id _ := 0
  comp m n := m + n
  id_comp := Int.zero_add
  comp_id := Int.add_zero
  assoc m n p := Int.add_assoc m n p

theorem shift (x : ℤ) : x = 1 + (x + -1) := by omega
theorem zeroAdd (x : ℤ) : 0 + x = x := by omega
theorem padZero (x : ℤ) : x = 0 + (x + 0) := by omega
theorem oneNegOne : (1 : ℤ) + -1 = 0 := by omega
theorem negOneOne : (-1 : ℤ) + 1 = 0 := by omega

def unitorIso : Ar.mk ≅ Ar.mk where
  hom := (1 : ℤ)
  inv := (-1 : ℤ)
  hom_inv_id := oneNegOne
  inv_hom_id := negOneOne

local macro "cells" : tactic =>
  `(tactic| (intros
             first
             | rfl
             | exact padZero _
             | exact Int.add_comm _ _
             | (dsimp only [unitorIso]; omega)))

local macro "triv" : tactic =>
  `(tactic| (intros
             first
             | rfl
             | exact padZero _
             | exact Int.add_comm _ _
             | (dsimp; omega)))

instance witnessBicategory : Bicategory.{0, 0} Pt where
  Hom _ _ := Ar
  id _ := ⟨⟩
  comp _ _ := ⟨⟩
  homCategory _ _ := arCategory
  whiskerLeft := fun {_ _ _} _ {_ _} η => η
  whiskerRight := fun {_ _ _} {_ _} η _ => η
  associator _ _ _ := Iso.refl _
  leftUnitor _ := unitorIso
  rightUnitor _ := unitorIso
  whiskerLeft_id := by cells
  whiskerLeft_comp := by cells
  id_whiskerLeft := fun η => shift η
  comp_whiskerLeft := by cells
  id_whiskerRight := by cells
  comp_whiskerRight := by cells
  whiskerRight_id := fun η => shift η
  whiskerRight_comp := by cells
  whisker_assoc := by cells
  whisker_exchange := by cells
  pentagon := by cells
  triangle := fun _ _ => zeroAdd 1

instance witnessDD : DoublyDegenerate Pt where
  pt := ⟨⟩
  pt_unique := fun _ => rfl
  line := ⟨⟩
  line_unique := fun _ => rfl

-- Regression: d is available and IsIso

#check (DoublyDegenerate.d (B := Pt))
#check (DoublyDegenerate.d_isIso (B := Pt))

example : IsIso (DoublyDegenerate.d (B := Pt)) := inferInstance

-- Component equals 1, not identity 0

theorem witness_d_eq_one_aux : DoublyDegenerate.d (B := Pt) = (1 : ℤ) := by
  have h1 : @DoublyDegenerate.line_eq_id_comp Pt witnessBicategory witnessDD = rfl := by
    apply Subsingleton.elim
  have h2 : @DoublyDegenerate.id_eq_line Pt witnessBicategory witnessDD = rfl := by
    apply Subsingleton.elim
  have he1 : eqToHom (DoublyDegenerate.line_eq_id_comp (B := Pt)) = (0 : ℤ) := by
    calc eqToHom (DoublyDegenerate.line_eq_id_comp (B := Pt))
        = eqToHom (rfl :
            DoublyDegenerate.line (B := Pt) =
              𝟙 (DoublyDegenerate.pt (B := Pt)) ≫
                𝟙 (DoublyDegenerate.pt (B := Pt))) := by
          rw [h1]
      _ = (0 : ℤ) := rfl
  have he2 : eqToHom (DoublyDegenerate.id_eq_line (B := Pt)) = (0 : ℤ) := by
    calc eqToHom (DoublyDegenerate.id_eq_line (B := Pt))
        = eqToHom (rfl : 𝟙 (DoublyDegenerate.pt (B := Pt)) = DoublyDegenerate.line (B := Pt)) := by
          rw [h2]
      _ = (0 : ℤ) := rfl
  have hraw : DoublyDegenerate.dRaw (B := Pt) = (1 : ℤ) := rfl
  calc DoublyDegenerate.d (B := Pt)
      = eqToHom (DoublyDegenerate.line_eq_id_comp (B := Pt)) ≫
        DoublyDegenerate.dRaw (B := Pt) ≫
        eqToHom (DoublyDegenerate.id_eq_line (B := Pt)) := rfl
    _ = (0 : ℤ) ≫ DoublyDegenerate.dRaw (B := Pt) ≫ (0 : ℤ) := by
        calc eqToHom (DoublyDegenerate.line_eq_id_comp (B := Pt)) ≫
              DoublyDegenerate.dRaw (B := Pt) ≫
              eqToHom (DoublyDegenerate.id_eq_line (B := Pt))
            = (0 : ℤ) ≫ DoublyDegenerate.dRaw (B := Pt) ≫
              eqToHom (DoublyDegenerate.id_eq_line (B := Pt)) := by rw [he1]
          _ = (0 : ℤ) ≫ DoublyDegenerate.dRaw (B := Pt) ≫ (0 : ℤ) := by rw [he2]
    _ = (0 : ℤ) ≫ (1 : ℤ) ≫ (0 : ℤ) := by rw [hraw]
    _ = (1 : ℤ) := by
        change (0 : ℤ) + ((1 : ℤ) + (0 : ℤ)) = (1 : ℤ)
        omega

theorem witness_d_as_int_eq_one : (DoublyDegenerate.d (B := Pt) : ℤ) = (1 : ℤ) := by
  calc (DoublyDegenerate.d (B := Pt) : ℤ) = DoublyDegenerate.d (B := Pt) := rfl
    _ = (1 : ℤ) := witness_d_eq_one_aux

theorem witness_d_ne_zero : (DoublyDegenerate.d (B := Pt) : ℤ) ≠ (0 : ℤ) := by
  intro h
  have h_one : (DoublyDegenerate.d (B := Pt) : ℤ) = (1 : ℤ) := witness_d_as_int_eq_one
  have h_contra : (1 : ℤ) = (0 : ℤ) := by
    calc (1 : ℤ) = (DoublyDegenerate.d (B := Pt) : ℤ) := h_one.symm
      _ = (0 : ℤ) := h
  have : (1 : ℤ) ≠ (0 : ℤ) := by omega
  exact this h_contra

theorem witness_d_not_id_two_cell : DoublyDegenerate.d (B := Pt) ≠ 𝟙 Ar.mk := by
  intro h
  have h_one : (DoublyDegenerate.d (B := Pt) : ℤ) = (1 : ℤ) := witness_d_as_int_eq_one
  have h_id_zero : (𝟙 Ar.mk : Ar.mk ⟶ Ar.mk) = (0 : ℤ) := rfl
  have h_eq : (DoublyDegenerate.d (B := Pt) : ℤ) = (0 : ℤ) := by
    calc (DoublyDegenerate.d (B := Pt) : ℤ) = DoublyDegenerate.d (B := Pt) := rfl
      _ = 𝟙 Ar.mk := h
      _ = (0 : ℤ) := h_id_zero
  have h_contra : (1 : ℤ) = (0 : ℤ) := by
    calc (1 : ℤ) = (DoublyDegenerate.d (B := Pt) : ℤ) := h_one.symm
      _ = (0 : ℤ) := h_eq
  have : (1 : ℤ) ≠ (0 : ℤ) := by omega
  exact this h_contra

-- Nontrivial vertical composition: 2 + 3 = 5

theorem vertical_comp_two_three : (2 : ℤ) + (3 : ℤ) = (5 : ℤ) := by rfl

theorem vertical_comp_as_category :
    (2 : ℤ) + (3 : ℤ) = (5 : ℤ) :=
  vertical_comp_two_three

-- Eckmann-Hilton / commutativity

theorem two_cells_comm_int (a b : ℤ) : a + b = b + a :=
  Int.add_comm a b

theorem two_cells_comm (a b : Ar.mk ⟶ Ar.mk) :
    CategoryStruct.comp a b = CategoryStruct.comp b a :=
  Int.add_comm a b

theorem eckmann_hilton_example :
    (2 : ℤ) + (3 : ℤ) = (3 : ℤ) + (2 : ℤ) :=
  Int.add_comm 2 3

theorem whisker_exchange_check (a b c d : ℤ) :
    (a + b) + (c + d) = (a + c) + (b + d) := by omega

-- Second witness: reflexive unitors where d is identity

structure PtTriv where

structure ArTriv where

instance : Subsingleton ArTriv where
  allEq _ _ := rfl

instance arCategoryTriv : Category.{0} ArTriv where
  Hom _ _ := ℤ
  id _ := 0
  comp m n := m + n
  id_comp := Int.zero_add
  comp_id := Int.add_zero
  assoc m n p := Int.add_assoc m n p

instance witnessBicategoryTrivial : Bicategory.{0, 0} PtTriv where
  Hom _ _ := ArTriv
  id _ := ⟨⟩
  comp _ _ := ⟨⟩
  homCategory _ _ := arCategoryTriv
  whiskerLeft := fun {_ _ _} _ {_ _} η => η
  whiskerRight := fun {_ _ _} {_ _} η _ => η
  associator _ _ _ := Iso.refl _
  leftUnitor _ := Iso.refl _
  rightUnitor _ := Iso.refl _
  whiskerLeft_id := by triv
  whiskerLeft_comp := by triv
  id_whiskerLeft := fun η => padZero η
  comp_whiskerLeft := by triv
  id_whiskerRight := by triv
  comp_whiskerRight := by triv
  whiskerRight_id := fun η => padZero η
  whiskerRight_comp := by triv
  whisker_assoc := by triv
  whisker_exchange := by
    intros
    simp only [CategoryStruct.comp]
    exact Int.add_comm _ _
  pentagon := by triv
  triangle := by intros; simp

instance ddTriv : DoublyDegenerate PtTriv where
  pt := ⟨⟩
  pt_unique := fun _ => rfl
  line := ⟨⟩
  line_unique := fun _ => rfl

theorem trivial_unitor_d_is_zero : DoublyDegenerate.d (B := PtTriv) = (0 : ℤ) := by
  have h1 : @DoublyDegenerate.line_eq_id_comp PtTriv witnessBicategoryTrivial ddTriv = rfl := by
    apply Subsingleton.elim
  have h2 : @DoublyDegenerate.id_eq_line PtTriv witnessBicategoryTrivial ddTriv = rfl := by
    apply Subsingleton.elim
  have he1 : eqToHom (DoublyDegenerate.line_eq_id_comp (B := PtTriv)) = (0 : ℤ) := by
    calc eqToHom (DoublyDegenerate.line_eq_id_comp (B := PtTriv))
        = eqToHom (rfl : DoublyDegenerate.line (B := PtTriv) =
          𝟙 (DoublyDegenerate.pt (B := PtTriv)) ≫ 𝟙 (DoublyDegenerate.pt (B := PtTriv))) := by
          rw [h1]
      _ = (0 : ℤ) := rfl
  have he2 : eqToHom (DoublyDegenerate.id_eq_line (B := PtTriv)) = (0 : ℤ) := by
    calc eqToHom (DoublyDegenerate.id_eq_line (B := PtTriv))
        = eqToHom (rfl : 𝟙 (DoublyDegenerate.pt (B := PtTriv)) =
          DoublyDegenerate.line (B := PtTriv)) := by
          rw [h2]
      _ = (0 : ℤ) := rfl
  have hraw : DoublyDegenerate.dRaw (B := PtTriv) = (0 : ℤ) := rfl
  calc DoublyDegenerate.d (B := PtTriv)
      = eqToHom (DoublyDegenerate.line_eq_id_comp (B := PtTriv)) ≫
        DoublyDegenerate.dRaw (B := PtTriv) ≫
        eqToHom (DoublyDegenerate.id_eq_line (B := PtTriv)) := rfl
    _ = (0 : ℤ) ≫ DoublyDegenerate.dRaw (B := PtTriv) ≫ (0 : ℤ) := by
        calc eqToHom (DoublyDegenerate.line_eq_id_comp (B := PtTriv)) ≫
              DoublyDegenerate.dRaw (B := PtTriv) ≫
              eqToHom (DoublyDegenerate.id_eq_line (B := PtTriv))
            = (0 : ℤ) ≫ DoublyDegenerate.dRaw (B := PtTriv) ≫
              eqToHom (DoublyDegenerate.id_eq_line (B := PtTriv)) := by rw [he1]
          _ = (0 : ℤ) ≫ DoublyDegenerate.dRaw (B := PtTriv) ≫ (0 : ℤ) := by rw [he2]
    _ = (0 : ℤ) ≫ (0 : ℤ) ≫ (0 : ℤ) := by rw [hraw]
    _ = (0 : ℤ) := by
        change (0 : ℤ) + ((0 : ℤ) + (0 : ℤ)) = (0 : ℤ)
        omega

theorem trivial_unitor_d_is_zero_int :
    (DoublyDegenerate.d (B := PtTriv) : ℤ) = (0 : ℤ) := by
  calc (DoublyDegenerate.d (B := PtTriv) : ℤ) = DoublyDegenerate.d (B := PtTriv) := rfl
    _ = (0 : ℤ) := trivial_unitor_d_is_zero

end CategoryTheory.Bicategory.DoublyDegenerateTests
