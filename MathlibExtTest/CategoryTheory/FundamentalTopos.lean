/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.FundamentalTopos
import Mathlib

/-!
# Tests for the fundamental theorem of topos theory

We check that presheaf categories on small categories are elementary toposes (using Mathlib's
cartesian closed structure and subobject classifier on presheaves), apply
`fundamental_topos_theory` to slices of presheaf toposes, among them the slice of presheaves on
`ℕ` over the representable presheaf of `3`, and derive the corollaries that iterated slices of a
topos are toposes and that every slice of a topos has a subobject classifier and is cartesian
closed.
-/

public section

universe u

namespace MathlibExtTest.CategoryTheory.FundamentalTopos

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open MathlibExt.CategoryTheory.FundamentalToposWanted.ToposTheory

/-- The category of presheaves of types on a small category is an elementary topos. -/
theorem isTopos_presheaf (C : Type u) [SmallCategory C] : IsTopos (Cᵒᵖ ⥤ Type u) :=
  ⟨inferInstance, inferInstance, ⟨inferInstance⟩, inferInstance⟩

/-- Every slice of a presheaf topos is an elementary topos. -/
theorem isTopos_over_presheaf (C : Type u) [SmallCategory C] (F : Cᵒᵖ ⥤ Type u) :
    IsTopos (Over F) :=
  fundamental_topos_theory (isTopos_presheaf C) F

/-- Presheaves on `ℕ` over the representable presheaf of `3` form an elementary topos. -/
example : IsTopos (Over (yoneda.obj (3 : ℕ))) :=
  isTopos_over_presheaf ℕ _

/-- Iterated slices of an elementary topos are elementary toposes. -/
theorem isTopos_over_over {E : Type*} [Category E] (hE : IsTopos E) {X : E} (Y : Over X) :
    IsTopos (Over Y) :=
  fundamental_topos_theory (fundamental_topos_theory hE X) Y

/-- Iterated slices of presheaves on `ℕ` form an elementary topos. -/
example (Y : Over (yoneda.obj (3 : ℕ))) : IsTopos (Over Y) :=
  isTopos_over_over (isTopos_presheaf ℕ) Y

/-- Every slice of an elementary topos has a subobject classifier. -/
theorem hasSubobjectClassifier_over {E : Type*} [Category E] (hE : IsTopos E) (X : E) :
    HasSubobjectClassifier (Over X) := by
  obtain ⟨-, -, -, h⟩ := fundamental_topos_theory hE X
  exact h

/-- Every slice of an elementary topos is cartesian closed for some cartesian monoidal
structure. -/
theorem exists_monoidalClosed_over {E : Type*} [Category E] (hE : IsTopos E) (X : E) :
    ∃ cm : CartesianMonoidalCategory (Over X),
      letI : MonoidalCategory (Over X) := cm.toMonoidalCategory
      Nonempty (MonoidalClosed (Over X)) := by
  obtain ⟨-, cm, h, -⟩ := fundamental_topos_theory hE X
  exact ⟨cm, h⟩

/-- Slices of presheaves on `ℕ` have a subobject classifier. -/
example (F : ℕᵒᵖ ⥤ Type) : HasSubobjectClassifier (Over F) :=
  hasSubobjectClassifier_over (isTopos_presheaf ℕ) F

end MathlibExtTest.CategoryTheory.FundamentalTopos

end
