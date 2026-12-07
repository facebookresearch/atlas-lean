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

public import Mathlib.CategoryTheory.Bicategory.Strict.Basic
public import MathlibExt.CategoryTheory.StrictThreeCategory.ToTricategory.Hom

/-!
# Strictness of strict-three-category hom-bicategories

The hom-bicategories already constructed by the strict-to-tricategory bridge are strict
2-categories. This neutral declaration is shared by the Gray bridge and transport API.
-/

@[expose] public section

namespace CategoryTheory
namespace StrictThreeCategory

universe u v w x

variable (C : StrictThreeCategory.{u, v, w, x})

/-- Every landed hom-bicategory of a strict 3-category is a strict 2-category. -/
theorem homBicategoryStrict (a b : AsTricategory C) :
    @Bicategory.Strict (C.One a b)
      (StrictThreeCategory.homBicategory C (a := a) (b := b)) := by
  let := StrictThreeCategory.homBicategory C (a := a) (b := b)
  exact
    { id_comp := fun α => C.twoOneIdLeft α
      comp_id := fun α => C.twoOneIdRight α
      assoc := fun α β γ => C.twoOneAssoc α β γ
      leftUnitor_eqToIso := fun _ => rfl
      rightUnitor_eqToIso := fun _ => rfl
      associator_eqToIso := fun _ _ _ => rfl }

end StrictThreeCategory
end CategoryTheory
