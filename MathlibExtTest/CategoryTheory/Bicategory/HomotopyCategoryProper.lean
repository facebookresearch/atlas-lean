/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Bicategory.HomotopyCategory
public import Mathlib.CategoryTheory.Bicategory.SingleObj
public import Mathlib.CategoryTheory.Monoidal.Types.Basic

/-!
# Clients of the ordinary bicategory homotopy category

Keep independent original objects and arbitrary one-cells. Class inverse
equations recover an actual equivalence with both specified one-cells.
The finite one-object example retains an ordinary noninvertible two-cell
from the empty type to the unit type; their classes remain distinct.
-/

@[expose] public section

universe w v u w' v' u'

namespace CategoryTheory.Bicategory.HomotopyCategoryProper

open HomotopyCategory

variable {B : Type u} [Bicategory.{w, v} B] {a b c : B}

omit [Bicategory B] in
/-- The original objects are retained literally. -/
theorem originalObjects (a b : B) :
    (HomotopyCategory.mk a).obj = a ∧ (HomotopyCategory.mk b).obj = b := ⟨rfl, rfl⟩

/-- The displayed composition uses the same original composable one-cells. -/
theorem originalComposition (f : a ⟶ b) (g : b ⟶ c) :
    homMk (f ≫ g) = homMk f ≫ homMk g := homMk_comp f g

/-- Reading back equal classes produces an actual two-cell isomorphism at the original endpoints. -/
theorem originalIso (f g : a ⟶ b) (h : homMk f = homMk g) : Nonempty (f ≅ g) :=
  (homMk_eq_iff f g).1 h

/-- Both prescribed inverse one-cells survive the construction of the actual adjoint equivalence. -/
theorem specifiedInverse (f : a ⟶ b) (g : b ⟶ a)
    (unit : homMk f ≫ homMk g = 𝟙 (HomotopyCategory.mk a))
    (counit : homMk g ≫ homMk f = 𝟙 (HomotopyCategory.mk b)) :
    (equivalenceOfClassInverse f g unit counit).hom = f ∧
      (equivalenceOfClassInverse f g unit counit).inv = g := ⟨rfl, rfl⟩

/-- The left triangle is a genuine triangle of the recovered original equivalence. -/
theorem leftTriangle (f : a ⟶ b) (g : b ⟶ a)
    (unit : homMk f ≫ homMk g = 𝟙 (HomotopyCategory.mk a))
    (counit : homMk g ≫ homMk f = 𝟙 (HomotopyCategory.mk b)) :
    leftZigzagIso (equivalenceOfClassInverse f g unit counit).unit
      (equivalenceOfClassInverse f g unit counit).counit = λ_ f ≪≫ (ρ_ f).symm :=
  (equivalenceOfClassInverse f g unit counit).left_triangle

/-- The other original one-cell has its genuine right triangle as well. -/
theorem rightTriangle (f : a ⟶ b) (g : b ⟶ a)
    (unit : homMk f ≫ homMk g = 𝟙 (HomotopyCategory.mk a))
    (counit : homMk g ≫ homMk f = 𝟙 (HomotopyCategory.mk b)) :
    rightZigzagIso (equivalenceOfClassInverse f g unit counit).unit
      (equivalenceOfClassInverse f g unit counit).counit = ρ_ g ≪≫ (λ_ g).symm :=
  (equivalenceOfClassInverse f g unit counit).right_triangle

/-- Reflection fixes the original forward one-cell, even when the inverse was specified only as a class. -/
theorem originalForward (f : a ⟶ b) [IsIso (homMk f)] :
    (equivalenceOfIsIso f).hom = f := rfl

section Pseudofunctor

variable {C : Type u'} [Bicategory.{w', v'} C]

/-- Pseudofunctor action retains the actual original one-cell map. -/
theorem originalMap (F : B ⥤ᵖ C) (f : a ⟶ b) :
    (HomotopyCategory.map F).map (homMk f) = homMk (F.map f) := rfl

/-- An original composition constraint gives the same equality after the quotient projection. -/
theorem originalMappedComposition (F : B ⥤ᵖ C) (f : a ⟶ b) (g : b ⟶ c) :
    (HomotopyCategory.map F).map (homMk (f ≫ g)) = homMk (F.map f ≫ F.map g) :=
  (homMk_eq_iff _ _).2 ⟨F.mapComp f g⟩

end Pseudofunctor

section NoninvertibleExample

/-- The actual unique object of the bicategory of cartesian types. -/
abbrev point := MonoidalSingleObj.star (Type)

/-- A genuine empty one-cell in the bicategory associated to the cartesian category of types. -/
def emptyCell : point ⟶ point := Empty

/-- A different genuine one-cell at the same object. -/
def unitCell : point ⟶ point := PUnit

/-- This is an ordinary two-cell, with no invertibility assumption. -/
def ordinaryTwoCell : emptyCell ⟶ unitCell := TypeCat.ofHom fun x => Empty.elim x

/-- The actual ordinary two-cell cannot be inverted. -/
theorem ordinaryTwoCell_not_isIso : ¬ IsIso ordinaryTwoCell := by
  intro h
  obtain ⟨g, _, _⟩ := h.out
  let f : PUnit ⟶ Empty := g
  exact Empty.elim (TypeCat.Hom.hom f PUnit.unit)

/-- Existence of an ordinary two-cell does not collapse distinct isomorphism classes of one-cells. -/
theorem emptyClass_ne_unitClass : homMk emptyCell ≠ homMk unitCell := by
  intro h
  obtain ⟨i⟩ := (homMk_eq_iff emptyCell unitCell).1 h
  let f : PUnit ⟶ Empty := i.inv
  exact Empty.elim (TypeCat.Hom.hom f PUnit.unit)

end NoninvertibleExample

end CategoryTheory.Bicategory.HomotopyCategoryProper
