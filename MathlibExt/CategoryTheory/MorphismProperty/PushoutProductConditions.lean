/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.LiftingProperties.PushoutProduct
public import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty

/-!
# Property-level pushout-product and pullback-Hom conditions

The unchanged source classes and lifting-adjunction proof are independent
of cartesian tensor and belong to the generic morphism-property owner.
-/

@[expose] public section

set_option autoImplicit false

universe v u

open CategoryTheory Limits MonoidalCategory
open scoped MonoidalCategory

namespace CategoryTheory.MorphismProperty

variable {C : Type u} [Category.{v} C]
variable [HasPushouts C] [HasPullbacks C]
variable [MonoidalCategory C] [MonoidalClosed C]

/-- The pushout-product of a P-map and a Q-map is an R-map. -/
def PushoutProductLe (P Q R : MorphismProperty C) : Prop :=
  ∀ ⦃A B K L : C⦄ (i : A ⟶ B) (j : K ⟶ L),
    P i → Q j → R ((Arrow.mk i □ Arrow.mk j).hom)

/-- The pullback-Hom of a P-map against a Q-map is an R-map. -/
def PullbackHomLe (P Q R : MorphismProperty C) : Prop :=
  ∀ ⦃A B X Y : C⦄ (i : A ⟶ B) (p : X ⟶ Y),
    P i → Q p →
      R (((Opposite.op (Arrow.mk i)) ⋔ Arrow.mk p).hom)

/-- The pushout-product condition against a left orthogonal is equivalent to
the corresponding pullback-Hom condition against a right orthogonal. -/
theorem pushoutProduct_le_llp_iff_pullbackHom_le_rlp
    (P Q R : MorphismProperty C) :
    PushoutProductLe P Q R.llp ↔ PullbackHomLe P R Q.rlp := by
  constructor
  · intro h A B X Y i p hi hp K L j hj
    apply MonoidalCategory.Arrow.PushoutProduct.hasLiftingProperty_mk_iff.mp
    exact h i j hi hj p hp
  · intro h A B K L i j hi hj X Y p hp
    apply MonoidalCategory.Arrow.PushoutProduct.hasLiftingProperty_mk_iff.mpr
    exact h i p hi hp j hj

end CategoryTheory.MorphismProperty
