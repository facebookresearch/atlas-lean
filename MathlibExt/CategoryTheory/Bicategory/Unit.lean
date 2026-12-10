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

public import Mathlib.CategoryTheory.Bicategory.Product
public import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
public import Mathlib.CategoryTheory.Discrete.Basic

/-!
# The terminal bicategory and canonical point pseudofunctors

The terminal bicategory is the ordinary discrete category on one object,
viewed as a locally discrete bicategory. Its canonical point pseudofunctor
retains the identity and composition comparisons. The established names
are retained for the complete weak unit data that use this provider.
-/

@[expose] public section

namespace CategoryTheory.Gurski

open Category Bicategory

universe x w v u uC vC wC

namespace UnitBicategory

/-- The unit bicategory, using the pinned ordinary discrete and locally discrete APIs. -/
abbrev Carrier : Type := LocallyDiscrete (Discrete PUnit)

/-- Its unique object. -/
def star : Carrier := ⟨⟨PUnit.unit⟩⟩

/-- Its object set is a singleton. This concerns the source unit bicategory. -/
theorem obj_eq (a : Carrier) : a = star := by
  rcases a with ⟨⟨a⟩⟩
  cases a
  rfl

/-- Its unique endomorphism is the identity. -/
theorem hom_eq (f : star ⟶ star) : f = 𝟙 star := by
  rcases f with ⟨⟨h⟩⟩
  rfl

/-- A specified normal unit functor for the existing chosen-object API. -/
def normalFunctor {C : Type uC} [Bicategory.{wC, vC} C] (I : C) :
    Pseudofunctor Carrier C :=
  (Bicategory.Prod.sectR I Carrier).toPseudofunctor.comp
    (Bicategory.Prod.fst C Carrier).toPseudofunctor

@[simp] theorem normalFunctor_obj {C : Type uC} [Bicategory.{wC, vC} C]
    (I : C) : (normalFunctor I).obj star = I := rfl

@[simp] theorem normalFunctor_map {C : Type uC} [Bicategory.{wC, vC} C]
    (I : C) : (normalFunctor I).map (𝟙 star) = 𝟙 I := rfl

section NormalConstraints

variable {C : Type uC} [Bicategory.{wC, vC} C]

/-- The specified normal unit functor retains a literal identity comparison. -/
theorem normalFunctor_mapId (X : C) (a : Carrier) :
    (normalFunctor X).mapId a = Iso.refl (𝟙 X) := by
  apply Iso.ext
  change (𝟙 (𝟙 X)) ≫ 𝟙 (𝟙 X) = 𝟙 (𝟙 X)
  exact Category.id_comp _

/-- Its original composition comparison is the inverse right unitor at the
identity one-cell. -/
theorem normalFunctor_mapComp (X : C) {a b c : Carrier}
    (f : a ⟶ b) (g : b ⟶ c) :
    (normalFunctor X).mapComp f g = (ρ_ (𝟙 X)).symm := by
  apply Iso.ext
  change (ρ_ (𝟙 X)).inv ≫ 𝟙 ((𝟙 X) ≫ (𝟙 X)) = (ρ_ (𝟙 X)).inv
  exact Category.comp_id _

end NormalConstraints

end UnitBicategory

end CategoryTheory.Gurski
