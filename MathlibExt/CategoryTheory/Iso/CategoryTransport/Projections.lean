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

public import MathlibExt.CategoryTheory.Iso.CategoryTransport

/-!
# Isomorphism projections over equal category carriers

The category dictionaries and endpoints are explicit witnesses. Projecting a
transported whole isomorphism therefore keeps its hom or inverse in the
correct hom type without unfolding an endpoint equality proof.
-/

@[expose] public section

namespace CategoryTheory

universe vC uC

/-- The hom projection respects a transport of the category and both objects. -/
theorem heq_iso_hom_categories
    {C C' : Type uC} {cC : Category.{vC} C} {cC' : Category.{vC} C'}
    {X Y : C} {X' Y' : C'}
    (hC : C = C') (hCategory : HEq cC cC')
    (hX : HEq X X') (hY : HEq Y Y')
    {I : @Iso C cC X Y} {J : @Iso C' cC' X' Y'}
    (hI : HEq I J) : HEq I.hom J.hom := by
  cases hC
  cases hCategory
  cases hX
  cases hY
  cases hI
  rfl

/-- The inverse projection respects the same complete category and object transport. -/
theorem heq_iso_inv_categories
    {C C' : Type uC} {cC : Category.{vC} C} {cC' : Category.{vC} C'}
    {X Y : C} {X' Y' : C'}
    (hC : C = C') (hCategory : HEq cC cC')
    (hX : HEq X X') (hY : HEq Y Y')
    {I : @Iso C cC X Y} {J : @Iso C' cC' X' Y'}
    (hI : HEq I J) : HEq I.inv J.inv := by
  cases hC
  cases hCategory
  cases hX
  cases hY
  cases hI
  rfl

end CategoryTheory
