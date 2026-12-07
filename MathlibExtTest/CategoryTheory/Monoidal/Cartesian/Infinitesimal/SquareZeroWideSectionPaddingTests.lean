/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroWideSectionPadding

/-! The full disk retains a varying square-zero tail even though its base is zero. -/

noncomputable section

open CategoryTheory Limits MonoidalCategory firstOrderInfinitesimals
open scoped RingObj

namespace SquareZeroWideSectionPaddingTests

attribute [local instance] obstructionRingObj

private abbrev D (X : Type) [Ring X] := firstOrderInfinitesimals X
private abbrev live := point ((0, 2) : Tail) (Prod.ext (by decide) (by decide))
private abbrev zeroTail := point ((0, 0) : Tail) (Prod.ext (by decide) (by decide))

private theorem sectionTail (a : Tail) (ha : a * a = 0) :
    (point a ha ≫ sectionMap ≫ ι Src ≫ (p true).hom) PUnit.unit = a := by
  rw [map_ι_assoc, pointCoord_assoc]
  rfl

private theorem sectionBase (a : Tail) (ha : a * a = 0) :
    (point a ha ≫ sectionMap ≫ ι Src ≫ b.hom) PUnit.unit = tailBase a := by
  rw [map_ι_assoc, pointCoord_assoc]
  rfl

private theorem sectionInteger (a : Tail) (ha : a * a = 0) :
    (point a ha ≫ sectionMap ≫ ι Src ≫ (p false).hom) PUnit.unit = a.1 := by
  rw [map_ι_assoc, pointCoord_assoc]
  rfl

private theorem compositeTail (a : Tail) (ha : a * a = 0) :
    (point a ha ≫ sectionMap ≫ map m.hom ≫ ι Tail) PUnit.unit = a := by
  rw [map_ι, map_ι_assoc, pointCoord_assoc]
  rfl

private theorem compositeBase (a : Tail) (ha : a * a = 0) :
    (point a ha ≫ sectionMap ≫ map m.hom ≫ ι Tail ≫ c.hom) PUnit.unit = tailBase a := by
  rw [map_ι_assoc, map_ι_assoc, pointCoord_assoc]
  rfl

/-- The literal section and right-inverse composite retain a nonzero tail at base zero,
and respond differently to the independent zero-tail input. -/
example : (live ≫ sectionMap ≫ ι Src ≫ b.hom) PUnit.unit = 0 ∧
    (live ≫ sectionMap ≫ ι Src ≫ (p false).hom) PUnit.unit = (0 : ℤ) ∧
    (live ≫ sectionMap ≫ ι Src ≫ (p true).hom) PUnit.unit = (0, 2) ∧
    (live ≫ sectionMap ≫ map m.hom ≫ ι Tail ≫ c.hom) PUnit.unit = 0 ∧
    (live ≫ sectionMap ≫ map m.hom ≫ ι Tail) PUnit.unit = (0, 2) ∧
    (zeroTail ≫ sectionMap ≫ ι Src ≫ (p true).hom) PUnit.unit = (0, 0) ∧
    (zeroTail ≫ sectionMap ≫ map m.hom ≫ ι Tail) PUnit.unit = (0, 0) :=
  ⟨sectionBase (0, 2) _, sectionInteger (0, 2) _, sectionTail (0, 2) _, compositeBase (0, 2) _,
    compositeTail (0, 2) _, sectionTail (0, 0) _, compositeTail (0, 0) _⟩

/-- Every proposed right inverse on the first factor would have to lift the missing
square-zero value `2` to a square-zero integer. -/
example (t : D A ⟶ D ℤ) : t ≫ map (internal reduction).hom ≠ 𝟙 (D A) := by
  let x := two PUnit.unit
  intro ht
  have read := congrArg (fun h : D A ⟶ D A ↦ ι A (h x)) ht
  have sq : ι ℤ (t x) * ι ℤ (t x) = 0 := ConcreteCategory.congr_hom (ι_mul_ι ℤ) (t x)
  have vanishes : ι ℤ (t x) = 0 := mul_self_eq_zero.mp sq
  have image := ConcreteCategory.congr_hom (map_ι (k false).hom) (t x)
  change ι A (map (internal reduction).hom (t x)) = reduction (ι ℤ (t x)) at image
  have input : ι A x = 2 := ConcreteCategory.congr_hom (pointCoord (2 : A) (by decide)) PUnit.unit
  change ι A (map (internal reduction).hom (t x)) = ι A x at read
  rw [image, vanishes, map_zero, input] at read
  exact (by decide : (0 : A) ≠ 2) read

/-- The padding required by factor-section extraction is impossible in this diagram. -/
example : ¬ (∃ pad : D A ⟶ D Tail, pad ≫ map c.hom = map (𝟙 A)) := by
  rintro ⟨pad, equation⟩
  let padding (j : Bool) (ne : false ≠ j) :
      {v : D A ⟶ firstOrderInfinitesimals (S j).X // v ≫ map (g j).hom = map (𝟙 A)} := by
    cases j
    · exact (ne rfl).elim
    · exact ⟨pad, equation⟩
  let extracted := diskWidePullbackFactorSection hp hq sourceLimit targetLimit
    k over m rfl legs false padding ⟨sectionMap, section_eq, section_base⟩
  exact noFactorSection ⟨extracted.val, extracted.property.1⟩

end SquareZeroWideSectionPaddingTests
