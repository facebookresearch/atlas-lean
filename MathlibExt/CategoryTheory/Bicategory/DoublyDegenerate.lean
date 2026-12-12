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

public import Mathlib.CategoryTheory.Bicategory.Basic
public import Mathlib.CategoryTheory.Bicategory.EqToHom
public import Mathlib.CategoryTheory.Monoidal.Category

/-!
# Doubly degenerate bicategories

A doubly degenerate bicategory has a single object and a single 1-cell up to
equality. Following Cheng–Gurski, such a bicategory determines a monoidal
category of 2-cells together with a distinguished invertible element `d`.

This module defines the structure `DoublyDegenerate`, derives subsingleton
instances for objects and 1-cells, extracts the induced monoidal structure on
`pt ⟶ pt`, and defines the distinguished invertible 2-cell `d` obtained from
the left unitor. All lemmas are bicategory-generic.

## Main definitions

* `DoublyDegenerate` — one object `pt` and one 1-cell `line` up to `eqToHom`.
* `instSubsingleton_obj`, `instSubsingleton_hom` — uniqueness forces subsingleton.
* `id_eq_line`, `line_comp_line`, `line_eq_id_comp` — 1-cell equalities from uniqueness.
* `toMonoidalCategory` — monoidal structure on `DD.pt ⟶ DD.pt`.
* `d` — distinguished invertible element `leftUnitor (𝟙 pt)` transported to `line`.
* `d_isIso` — `d` is an isomorphism.
-/

@[expose] public section

namespace CategoryTheory
namespace Bicategory

open CategoryTheory.MonoidalCategory

universe w v u

/-- A bicategory with one object `pt` and one 1-cell `line` up to equality.
This is the usual strict formulation of double degeneracy used to extract a
monoidal structure on 2-cells. -/
class DoublyDegenerate (B : Type u) [Bicategory.{w, v} B] where
  /-- The unique object. -/
  pt : B
  /-- Every object equals `pt`. -/
  pt_unique : ∀ X : B, X = pt
  /-- The distinguished 1-cell `pt ⟶ pt`. -/
  line : pt ⟶ pt
  /-- Every 1-cell equals `line` up to transports. -/
  line_unique : ∀ {X Y : B} (f : X ⟶ Y),
    f = eqToHom (pt_unique X) ≫ line ≫ eqToHom (pt_unique Y).symm

namespace DoublyDegenerate

variable {B : Type u} [Bicategory.{w, v} B] [DD : DoublyDegenerate B]

lemma pt_unique_self : DD.pt_unique DD.pt = rfl := by apply Subsingleton.elim

/-- Objects are subsingleton when doubly degenerate. -/
instance instSubsingleton_obj : Subsingleton B where
  allEq X Y := by rw [DD.pt_unique X, DD.pt_unique Y]

/-- 1-cells are subsingleton when doubly degenerate. -/
instance instSubsingleton_hom (X Y : B) : Subsingleton (X ⟶ Y) where
  allEq f g := by rw [DD.line_unique f, DD.line_unique g]

/-- The identity 1-cell on `pt` equals the distinguished line. -/
lemma id_eq_line : 𝟙 DD.pt = DD.line := by apply Subsingleton.allEq

/-- The line composes with itself to itself. -/
lemma line_comp_line : DD.line ≫ DD.line = DD.line := by apply Subsingleton.allEq

/-- The line equals `𝟙 pt ≫ 𝟙 pt`, giving the shape needed for `d`. -/
lemma line_eq_id_comp : DD.line = 𝟙 DD.pt ≫ 𝟙 DD.pt := by apply Subsingleton.allEq

/-- The endomorphism category `pt ⟶ pt` inherits a monoidal structure with
tensor given by bicategorical composition. This is the standard extraction of
a monoidal category from a doubly degenerate bicategory. -/
instance toMonoidalCategory : MonoidalCategory (DD.pt ⟶ DD.pt) where
  tensorObj f g := f ≫ g
  whiskerLeft X _ _ f := Bicategory.whiskerLeft X f
  whiskerRight f Y := Bicategory.whiskerRight f Y
  tensorHom f g := Bicategory.whiskerRight f _ ≫ Bicategory.whiskerLeft _ g
  tensorUnit := 𝟙 DD.pt
  associator X Y Z := Bicategory.associator X Y Z
  leftUnitor X := Bicategory.leftUnitor X
  rightUnitor X := Bicategory.rightUnitor X
  tensorHom_def f g := rfl
  id_tensorHom_id X Y := by
    simp [Bicategory.id_whiskerRight, Bicategory.whiskerLeft_id]
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := by
    simp only [Category.assoc, Bicategory.whiskerLeft_comp, Bicategory.comp_whiskerRight]
    conv => lhs; arg 2; rw [← Category.assoc]; arg 1; rw [Bicategory.whisker_exchange]
    simp only [Category.assoc]
  whiskerLeft_id X Y := by simp [Bicategory.whiskerLeft_id]
  id_whiskerRight X Y := by simp [Bicategory.id_whiskerRight]
  associator_naturality f₁ f₂ f₃ := by
    simp only [Category.assoc, Bicategory.whiskerLeft_comp, Bicategory.comp_whiskerRight]
    conv_lhs => rw [Bicategory.associator_naturality_right]
    conv_lhs => arg 2; rw [← Category.assoc]; arg 1; rw [Bicategory.associator_naturality_middle]
    conv_lhs => arg 2; rw [Category.assoc]
    conv_lhs => rw [← Category.assoc]; rw [Bicategory.associator_naturality_left]
    simp only [Category.assoc]
  leftUnitor_naturality f := Bicategory.leftUnitor_naturality f
  rightUnitor_naturality f := Bicategory.rightUnitor_naturality f
  pentagon W X Y Z := Bicategory.pentagon W X Y Z
  triangle X Y := Bicategory.triangle X Y

/-- Isomorphism between `𝟙 pt` and `line` from `id_eq_line`. -/
def idToLineIso : 𝟙 DD.pt ≅ DD.line := eqToIso id_eq_line

/-- Raw left unitor component at `𝟙 pt`, i.e. `(𝟙 pt ≫ 𝟙 pt) ⟶ 𝟙 pt`. -/
abbrev dRaw : (𝟙 DD.pt ≫ 𝟙 DD.pt) ⟶ 𝟙 DD.pt := (Bicategory.leftUnitor (𝟙 DD.pt)).hom

/-- Distinguished invertible 2-cell `d : line ⟶ line` obtained by transporting
`leftUnitor (𝟙 pt)` along `line = 𝟙 pt ≫ 𝟙 pt` and `𝟙 pt = line`. -/
def d : DD.line ⟶ DD.line :=
  eqToHom line_eq_id_comp ≫
    dRaw ≫
    eqToHom id_eq_line

/-- `d` is an isomorphism, as it is a composite of isomorphisms. -/
theorem d_isIso : IsIso (d : DD.line ⟶ DD.line) := by
  unfold d dRaw
  infer_instance

/-- `d` as an instance, enabling `IsIso` search. -/
instance : IsIso (d : DD.line ⟶ DD.line) := d_isIso

end DoublyDegenerate

end Bicategory
end CategoryTheory
